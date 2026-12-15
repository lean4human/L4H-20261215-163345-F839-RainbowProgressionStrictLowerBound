# A strict lower bound for the rainbow progression threshold

## Original statement

For every integer $k\ge 3$, the threshold exists and satisfies $\lfloor k^2/4\rfloor<T_k$.

## Source or original work

The Garden credits Jacob Fox, Veselin Jungić, Mohammad Mahdian, Jaroslav Nešetřil and Radoš Radoičić. Their paper lists Jacob Fox as Jacob Licht.

## Definitions and assumptions

For integers $k\ge 3$, let $T_k$ be the least positive integer $t$ such that for every positive integer $n$, every coloring of $\{1,\ldots,tn\}$ using each of $t$ colors exactly $n$ times contains a progression of $k$ terms with positive common difference and pairwise distinct colors.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Long rainbow arithmetic progressions

https://web.archive.org/web/20241203145547id_/http://www.openproblemgarden.org/op/long_rainbow_arithemtic_progressions

File SHA-256: 1c8dabe02dbad10ed6cfa5b668cbe413eb3694ee373a34529430967ad0a7cdbb

Open Problem Garden, node 426, Discussion, second paragraph, JLMNR strict lower bound

For $ k\in \mathbb{N} $ let $ T_k $ denote the minimal number $ t\in \mathbb{N} $ such that there is a rainbow $ AP(k) $ in every equinumerous $ t $-coloring of $ \{ 1,2,\ldots ,tn\} $ for every $ n\in \mathbb{N} $

A $ t $-coloring of $ \{ 1,2,\ldots, tn\} $ is equinumerous if each color is used $ n $ times. An arithmetic progression is rainbow if it does not containt two terms of the same color.

In [JLMNR] it was proved that $ \lfloor \frac{k^2}{4}\rfloor <T_k\leq \frac{k(k-1)^2}{2} $.
