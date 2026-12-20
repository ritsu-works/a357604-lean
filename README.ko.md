# OEIS A357604의 증가폭이 기록을 세우는 위치

[English](README.md) · [日本語](README.ja.md) · **한국어** · [Lean 최종 정리](A357604.lean#L644) · [검증 기록](verification.txt) · [GitHub Actions](https://github.com/ritsu-works/a357604-lean/actions/workflows/verify.yml)

[A357604](https://oeis.org/A357604)의 증가폭이 이전의 모든 증가폭보다 커지는 위치를 Lean 4로 증명했다. 기록을 세우는 위치는 정확히 [A135972](https://oeis.org/A135972)의 양의 항들이다.

## 명제

$a(n)$은 $1 \le k \le n$ 중 $\lfloor n/k \rfloor$가 소수의 양의 정수 거듭제곱인 $k$의 개수다. 몫이 같아도 분모가 다르면 따로 센다. 증가폭 $\Delta(n)=a(n+1)-a(n)$은 음수도 가능하므로 정수로 계산한다.

**양의 정수 $n$에서 증가폭이 새 기록을 세울 필요충분조건은 $n=2^j-1$인 양의 정수 $j$가 존재하고 $n$이 소수가 아닌 것이다.**

첫 위치인 1은 비교할 앞선 값이 없으므로 기록이다. $n=3$의 증가폭은 1로 첫 기록과 같아서 제외한다. 다음 기록은 $n=15$에서 수열의 값이 6에서 8로 증가할 때 나온다.

| 처음 다섯 기록의 위치 | 1 | 15 | 63 | 255 | 511 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 증가폭 | 1 | 2 | 3 | 4 | 5 |

## 증명의 핵심

$J(N)=a(N)-a(N-1)$로 두면 $\Delta(n)=J(n+1)$이다. 이처럼 기준을 한 칸 옮겨서 2의 거듭제곱에서 증가폭을 비교한다.

1. [`jump_eq`](A357604.lean#L69)는 $N-1$에서 $N$으로 넘어갈 때 몫이 바뀌는 분모가 $N$의 약수임을 이용한다. 새로 조건을 만족하는 항과 조건에서 빠지는 항을 약수로 세어 차를 구한다.
2. [`dyadic_max`](A357604.lean#L539)는 $2^k \le N \lt 2^{k+1}$이면 $J(N) \le J(2^k)$임을 보인다. 따라서 구간 안에서 왼쪽 끝점과 동률이 나올 수는 있어도 그 값을 넘어설 수는 없다.
3. [`F_step`](A357604.lean#L456)은 $2^j-1$이 소수이면 직전 구간의 왼쪽 끝점과 증가폭이 같고, 소수가 아니면 정확히 1만큼 더 크다는 것을 보인다. 이로써 기록이 생기는 위치가 결정된다.

[최종 정리](A357604.lean#L644)는 [수열의 원래 정의](A357604.lean#L625)로 돌아가 양방향을 증명한다. 모든 양의 정수에 적용되며 외부 수치표를 읽지 않는다.

## 검증 방법

Bash, Git, [elan](https://github.com/leanprover/elan)을 설치하고 저장소 최상위 폴더에서 실행한다.

```bash
bash check.sh
```

GitHub Actions는 푸시와 풀 리퀘스트마다 새 Ubuntu 환경에서 `SHA256SUMS`에 기록된 파일을 대조한 뒤 `bash check.sh`를 실행한다.

첫 실행에는 Lean 4.19.0과 Mathlib v4.19.0 및 의존성을 받을 인터넷 연결이 필요하다. 이미 같은 버전의 Lean과 컴파일된 Mathlib이 각각 `PATH`, `LEAN_PATH`에 설정된 환경에서는 `bash check.sh --env`로 실행한다.

[Replay.lean](Replay.lean)은 별도 Lean 프로세스에서 의존 모듈을 불러와 증명 파일의 선언을 커널로 재검사한다. 새 공리를 추가하면 검증에 실패한다. 최종 정리가 의존하는 공리는 `propext`, `Classical.choice`, `Quot.sound`로 제한한다. [검증 기록](verification.txt)은 의존성을 미리 설치한 환경에서 얻었으며 선언 134개가 재검사를 통과했다. 두 검사 모두 같은 Lean 커널을 사용한다.

## 선행 연구와 범위

- Thomas Scheuerle는 2022년 10월 [OEIS 댓글](https://oeis.org/A357604)에서 증가폭 기록 위치의 필요조건을 추측했다. 이 저장소는 그 역도 증명한다. 별도의 하락폭 추측은 [Chihiro-g가 반례를 제시했다](https://github.com/lefttosolve2/open-math-agents/pull/40550).
- [2026년 12월 3일 공개된 글](https://github.com/globalskymail-ctrl/oeis-proofs/blob/178478394ac490ede9f9ebc64e6fd4967498c14d/proofs/A350000-A359999/A357604.pdf)은 약수 합 항등식과 2의 거듭제곱에서의 증가폭, 최댓값의 점근식을 제시했다. 기록 위치의 완전한 분류는 미해결로 남겼다.
- 2026년 12월 17일 [Chihiro-g가 같은 필요충분조건을 Lean 4로 검증했다고 발표했다](https://github.com/lefttosolve2/open-math-agents/issues/307204). [12월 19일 제안](https://github.com/lefttosolve2/open-math-agents/pull/321649)은 증가폭 문제를 별도 항목으로 등록해 달라는 요청이다.

이 저장소에는 ChatGPT를 활용해 독립적으로 작성한 형식 증명을 공개한다. 최초 증명, 동료 심사 완료 또는 Left to Solve의 공식 채택을 주장하지 않는다.
