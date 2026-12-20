# OEIS A357604 の増加幅が最大記録を更新するのはいつか

[English](README.md) · **日本語** · [한국어](README.ko.md) · [Lean の定理](A357604.lean#L644) · [検証ログ](verification.txt) · [GitHub Actions](https://github.com/ritsu-works/a357604-lean/actions/workflows/verify.yml)

数列 [A357604](https://oeis.org/A357604) で、隣り合う項の差がそれまでの最大値を上回るのは、どの添字でしょうか。該当する添字は **素数でない正のメルセンヌ数**、つまり [A135972](https://oeis.org/A135972) の正の項とちょうど一致します。この必要十分条件を Lean 4 で証明しました。

## 定理

$1 \le k \le n$ を満たす整数 $k$ のうち、$\lfloor n/k \rfloor$ が素数の正の整数乗になるものの個数を $a(n)$ とします。商が同じでも、分母 $k$ が異なれば別々に数えます。差 $\Delta(n)=a(n+1)-a(n)$ は負になることもあるので、整数として計算します。

任意の正の整数 $n$ について、[定理 `Upward.A357604_upward`](A357604.lean#L644) は次の同値関係を示します。

$$
\big(\forall i,\ 1 \le i \lt n \implies \Delta(i) \lt \Delta(n)\big)
\iff
\big(\exists j \ge 1,\ n=2^j-1\big) \land \neg\operatorname{Prime}(n).
$$

最初の $n=1$ は比較対象がないため、記録に含めます。$\Delta(3)=\Delta(1)=1$ のように、過去最大と並ぶだけでは記録を更新しません。

次に記録を更新するのは $n=15$ です。$a(15)$ では $k=2$ から $7$ までの 6 個が条件を満たします。$a(16)$ では $k=1$ から $8$ までの 8 個に増えるので、$\Delta(15)=8-6=2$ です。

| 記録を更新する最初の 5 つの添字 $n$ | 1 | 15 | 63 | 255 | 511 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 増加幅 $\Delta(n)$ | 1 | 2 | 3 | 4 | 5 |

## 証明の流れ

$J(N)=a(N)-a(N-1)$ と置くと、$\Delta(n)=J(n+1)$ です。添字を 1 つずらすと、記録の候補を 2 の累乗に絞り込めます。

1. **約数を使って差を表す。** [`jump_eq`](A357604.lean#L69) では、$N-1$ から $N$ に移るとき、商が変わるのは分母 $k$ が $N$ の約数のときだけだと分かります。$d=N/k$ と置くと、商は $d-1$ から $d$ に変わります。各約数 $d$ について、$d$ が素数のべきなら 1 を足し、$d-1$ が素数のべきなら 1 を引きます。その合計が $J(N)$ です。
2. **区間の左端で最大値を取ることを示す。** [`dyadic_max`](A357604.lean#L539) は、$2^k \le N \lt 2^{k+1}$ ならば $J(N) \le J(2^k)$ となることを示します。したがって、区間の左端を過ぎると、次の区間に入るまで記録は更新されません。
3. **隣り合う区間の最大値を比べる。** [`F_step`](A357604.lean#L456) によると、$J(2^j)-J(2^{j-1})$ は $2^j-1$ が素数なら 0、それ以外なら 1 です。これで、どの左端で記録が更新されるかが決まります。

最後に [数列の元の定義](A357604.lean#L625) に戻って両方向の含意を証明します。証明はすべての正の整数を対象とし、外部の数表を参照しません。

## 検証方法

Bash、Git、[elan](https://github.com/leanprover/elan) を用意し、リポジトリのルートで実行します。

```bash
bash check.sh
```

プッシュ時とプルリクエスト時には、GitHub Actions が新しい Ubuntu 環境で `SHA256SUMS` に記載したファイルの整合性を確認し、`bash check.sh` を実行します。

初回は Lean 4.19.0、Mathlib v4.19.0 とその依存パッケージを取得するためにインターネット接続が必要です。同じバージョンの Lean とコンパイル済みの Mathlib をそれぞれ `PATH` と `LEAN_PATH` で参照できる環境では、`bash check.sh --env` を実行できます。

[Replay.lean](Replay.lean) は別の Lean プロセスで依存モジュールを読み込み、コンパイル済みの宣言をカーネルで再検査します。新たな公理の追加を拒否し、最終定理が依存する公理を `propext`、`Classical.choice`、`Quot.sound` に限定します。[検証ログ](verification.txt) では、依存パッケージをあらかじめ用意した環境で 134 個の宣言が再検査に合格しています。どちらの検査にも同じ Lean カーネルを用いています。

## 先行研究と本証明の範囲

- Thomas Scheuerle は 2022 年 10 月の [OEIS へのコメント](https://oeis.org/A357604) で、記録を更新する添字が満たす必要条件を予想しました。ここではその逆も証明しています。減少幅に関する別の予想には [Chihiro-g が反例を示しています](https://github.com/lefttosolve2/open-math-agents/pull/40550)。
- [2026 年 12 月 3 日のノート](https://github.com/globalskymail-ctrl/oeis-proofs/blob/178478394ac490ede9f9ebc64e6fd4967498c14d/proofs/A350000-A359999/A357604.pdf) は、約数和の恒等式、2 の累乗での増加幅、増加幅の累積最大値の漸近評価を示しました。記録を更新する添字の完全な分類は未解決のまま残されました。
- 2026 年 12 月 17 日に [Chihiro-g が同じ必要十分条件の証明を手元の Lean 4 で検証したと報告しました](https://github.com/lefttosolve2/open-math-agents/issues/307204)。[12 月 19 日の提案](https://github.com/lefttosolve2/open-math-agents/pull/321649) は、増加幅の問題を独立した項目として登録するよう求めています。

このリポジトリでは、ChatGPT を活用して独自に作成した形式証明を公開しています。世界初の証明であること、査読を経たこと、Left to Solve に正式採用されたことのいずれも主張していません。
