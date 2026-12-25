# 首次六重命中的复核

本文与[数学证明第 10 节](../MO-420694.md)配合使用。令 $D=823116029$，$t=411558014$，$U=2^t$。两个完整的十进制区间编号在独立压缩包 MO-420694-R6.zip 中，大整数文件不随轻量研究包重复附送。

| 文件 | 内容 |
|---|---|
| [digits.json](digits.json) | 首尾 60 位、十进制长度、二进制长度、文件和整数摘要 |
| [r6_cert.json](r6_cert.json) | 六重格基的两个缩放区间、奇偶性、搜索界和优胜候选 |
| [r5_cert.json](r5_cert.json) | 对照试验数据，复现已知五重纪录 |

以下命令假定工作目录是本说明所在的 `sixth` 文件夹。大整数运算较慢，需要千兆字节量级的内存和磁盘空间。原始运行中，分段校验圆周率的程序峰值工作集约 1.4 GiB。完整重算建议在空目录准备好脚本或用新的输出文件名。生成圆周率的程序拒绝覆盖同名文件。

## 第一层　几秒钟的核验

Python 3.9 以上即可，无第三方依赖。

```sh
python ../verify420694.py
python light_check.py
python digit_bound.py digits.json
```

第一项核验小偏移图、前五重首次纪录、余量、概率表及位数下界。第二项基于所附有理区间，独立扩大一圈搜索矩形并枚举。第六重应有 20 个格点，正弦满足条件的系数有三对，最早为 $(0,1)$。余弦符合奇偶性和窗口条件的只有 $(3,18)$。脚本还检查七重分离所用的关键数值。第三项用缩短的整数区间反复平方，检查两个编号的位数和前 28 位。

这一层接受 JSON 里的格基区间、奇偶性与行列式为输入。验证这些输入需要第二层或第三层。各程序都不能替代正文里的无穷范围推导。

## 第二层　从十进制答案反推格基

这一层无需重跑分治欧几里得算法。本地实测使用 64 位 Python 3.12、gmpy2 2.3.2、GMP 6.3.0、MPFR 4.2.2。在 Python 环境中安装 `gmpy2==2.3.2`。将大整数包的两个文本文件解压到此目录下的 `decimal6` 子目录，然后运行

```sh
python cert_pi.py 823116544 pi_chud.bin 12 --produce
python invert_record.py r6_cert.json pi_chud.bin decimal6
```

第一个命令通过 Chudnovsky 公式和纯整数不等式生成圆周率区间。文件无符号、大端、无文件头，大小 102,889,569 字节。SHA-256 应为 `a4a1e13cd319f11ec619175924e16e5ebe8070d696331888be18ff261ba4ae7d`。

第二个命令从两个十进制文件推回整数格基并逐行核对。它检查整除性、奇偶性、基行列式和所有缩放区间，最后重新筛选候选。再结合第一层和研究稿，得到两个十进制文件确为首次编号的证书。这里逆变换矩阵的行列式是 $-3$，恢复出的整数格基的行列式是 $-1$。

## 第三层　从头寻找两个整数

已有上一层的 `pi_chud.bin` 时，直接运行

```sh
python CFbasis.py 823116029 823116544 pi_chud.bin b6_
python records.py 823116029 823116544 pi_chud.bin b6_ r6_new_
python light_check.py r6_new_cert.json
python decimal_records.py r6_new_ new_decimal6
python digit_bound.py new_decimal6/digits.json
```

第一行用分治欧几里得算法寻找两组整数对，输出 `b6_0.bin` 与 `b6_1.bin`。下一步独立检查行列式、余量和所有可能系数，生成 `r6_new_X.bin`、`r6_new_Y.bin` 及新的小证书。每个二进制整数为无符号大端表示，文本文件为单行 ASCII 十进制数，末尾有一个 LF。十进制写出后再读回，必须与二进制整数相等。

另可直接测试 MPFR 并核验其舍入。下面第二行重新做一次纯整数级数验证，需要额外时间。

```sh
python large_pi.py 823116544 pi_mpfr.bin
python cert_pi.py 823116544 pi_mpfr.bin 12
```

本次实际执行了 MPFR 和整数级数两条路径，比较了全部字节。正向搜索用整数级数的文件，十进制反推用 MPFR 文件。通过压缩包解压流再次核验了两份十进制文件的摘要。

## 小型回归试验

下列命令用同一套算法复现正弦 $823116029$ 和余弦 $1191892412$ 两个首次五重纪录，计算量很小。

```sh
python cert_pi.py 512 pi_demo.bin 4 --produce
python CFbasis.py 55 512 pi_demo.bin demo_basis_
python records.py 55 512 pi_demo.bin demo_basis_ demo_records_
python decimal_records.py demo_records_ demo_decimal
python invert_record.py demo_records_cert.json pi_demo.bin demo_decimal
```

## 数据格式和核验范围

每个格基文件依次保存 $h_i,m_i$。两个数均先用八字节大端无符号整数指明数据字节数，再跟无符号大端整数本体。JSON 坐标区间的端点都已乘以 `scale`，必须除以这个整数。`candidates` 字段只展示到两个首个命中中较大的 $h$ 为止，`count` 统计整个矩形，轻量程序会独立枚举完整矩形。

`res420.py` 只记录耗时与内存。`large_pi.py` 中的 `slow_priority` 只降低当前计算进程的调度优先级。时间和内存读数都没有参与数学判断。
