"""Check the two generating function numerators on 100 Pell terms."""
X,Y = 1,0
a = [0]
b = [0]
for j in range(1,101):
    X,Y = 3*X+4*Y,2*X+3*Y
    assert X*X-2*Y*Y == 1
    a.append(X*X)
    b.append(Y*Y)
a.insert(2,243)
b.insert(2,121)
assert a[1:6] == [9,243,289,9801,332929]
assert b[1:6] == [4,121,144,4900,166464]
for seq,expected in [(a,[0,-9,72,7901,-8182,234]), (b,[0,-4,19,3951,-4091,117])]:
    result = [sum(c*seq[k-i] for i,c in enumerate([-1,35,-35,1]) if i<=k)
              for k in range(len(seq))]
    assert result == expected + [0]*(len(seq)-6)
    print("terms",seq[1:7],"numerator (ascending)",result[:6])
