/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowShape

/-!
# Arithmetic tally for row classes
-/

namespace SuperlinearMcsp.RowClass

private theorem scalar_interval {l n g : ℕ}
    (hn : 128*l ≤ n) (hg : 32 ≤ g) :
    (g+3)*n ≤ 2*g*(n-18*l) := by
  have hn72 : 72*l ≤ n := by omega
  have hn36 : 36*l ≤ n := by omega
  have hhalf : n ≤ 2*(n-36*l) := by omega
  have hdecomp36 : 36*l+(n-36*l)=n := by omega
  have hmid36 : 36*l+(n-36*l)-36*l = n-36*l := by omega
  have hmid18 : 36*l+(n-36*l)-18*l = 18*l+(n-36*l) := by omega
  have hthree : 3*n ≤ g*(n-36*l) := by
    calc
      3*n ≤ 16*n := by omega
      _ ≤ 16*(2*(n-36*l)) := Nat.mul_le_mul_left 16 hhalf
      _ = 32*(n-36*l) := by omega
      _ ≤ g*(n-36*l) := Nat.mul_le_mul_right _ hg
  have hdecomp : n-18*l = 18*l+(n-36*l) := by omega
  calc
    (g+3)*n = g*n+3*n := by ring
    _ ≤ g*n+g*(n-36*l) := Nat.add_le_add_left hthree _
    _ = 2*g*(n-18*l) := by
      rw [← hdecomp36]
      rw [hmid36, hmid18]
      ring

theorem tally {n l k g p w F N J : ℕ}
    (hl : 1 ≤ l) (hn : 128*l ≤ n) (hg : 32 ≤ g) (hk : k = p*g)
    (hw : n ≤ w) (hwide : 4*w ≤ g*n) (hM : k*w+F ≤ N)
    (hJ : J*k*(n-18*l) ≤ (k*w+F)*g + k*w + 2*k*n) :
    J*k*n ≤ 2*(k*w+F)*g ∧
      (p*J+9*p)*n^2 ≤ (k*w+F)*n + 2*k*n^2 + 40*l*N := by
  let M := k*w+F
  have hn18 : 18*l < n := by omega
  have hden : 0 < n-18*l := by omega
  have hkn : k*n ≤ k*w := Nat.mul_le_mul_left k hw
  have h2kn : 2*k*n ≤ 2*(k*w) := by
    calc
      2*k*n = 2*(k*n) := by ring
      _ ≤ 2*(k*w) := Nat.mul_le_mul_left 2 hkn
  have hextra : k*w+2*k*n ≤ 3*M := by
    calc
      k*w+2*k*n ≤ k*w+2*(k*w) := Nat.add_le_add_left h2kn (k*w)
      _ = 3*(k*w) := by omega
      _ ≤ 3*M := Nat.mul_le_mul_left 3 (by dsimp [M]; omega)
  have hJ' : J*k*(n-18*l) ≤ M*g+(k*w+2*k*n) := by
    simpa [M, Nat.add_assoc] using hJ
  have hbase : J*k*(n-18*l) ≤ M*g+3*M := by
    exact hJ'.trans (Nat.add_le_add_left hextra (M*g))
  have hbaseN := Nat.mul_le_mul_right n hbase
  have hnum : (M*g+3*M)*n ≤ 2*M*g*(n-18*l) := by
    calc
      (M*g+3*M)*n = M*((g+3)*n) := by ring
      _ ≤ M*(2*g*(n-18*l)) := Nat.mul_le_mul_left M (scalar_interval hn hg)
      _ = 2*M*g*(n-18*l) := by ring
  have hfirst : J*k*n ≤ 2*M*g := by
    by_contra hnot
    have hgt : 2*M*g < J*k*n := Nat.lt_of_not_ge hnot
    have hmul := Nat.mul_lt_mul_of_pos_right hgt hden
    have hle : (J*k*n)*(n-18*l) ≤ 2*M*g*(n-18*l) := by
      calc
        (J*k*n)*(n-18*l) = (J*k*(n-18*l))*n := by ring
        _ ≤ (M*g+3*M)*n := hbaseN
        _ ≤ 2*M*g*(n-18*l) := hnum
    exact (not_lt_of_ge hle) hmul
  have hgpos : 0 < g := by omega
  have hcancel : p*J*n ≤ 2*M := by
    have heq : J*k*n = (p*J*n)*g := by rw [hk]; ring
    have hmul : (p*J*n)*g ≤ (2*M)*g := by
      calc
        (p*J*n)*g = J*k*n := heq.symm
        _ ≤ 2*M*g := hfirst
    exact Nat.le_of_mul_le_mul_right hmul hgpos
  have hn18le : 18*l ≤ n := by omega
  have hnsub : n-18*l+18*l = n := Nat.sub_add_cancel hn18le
  have hidentity : p*J*n^2*g = (J*k*(n-18*l))*n+18*l*p*J*n*g := by
    calc
      p*J*n^2*g = (p*J*n*g)*n := by ring
      _ = (p*J*n*g)*(n-18*l+18*l) := by rw [hnsub]
      _ = (J*k*(n-18*l))*n+18*l*p*J*n*g := by rw [hk]; ring
  have hJmul := Nat.mul_le_mul_right n hJ
  have hmid : p*J*n^2*g ≤ M*n*g+k*w*n+2*k*n^2+18*l*p*J*n*g := by
    calc
      p*J*n^2*g = (J*k*(n-18*l))*n+18*l*p*J*n*g := hidentity
      _ ≤ ((M*g+k*w+2*k*n)*n)+18*l*p*J*n*g :=
        Nat.add_le_add_right hJmul _
      _ = M*n*g+k*w*n+2*k*n^2+18*l*p*J*n*g := by ring
  have htail : k*w*n+2*k*n^2+9*p*n^2*g ≤ 2*k*g*n^2 := by
    have hX : 4*(k*w*n) ≤ k*g*n^2 := by
      calc
        4*(k*w*n) = (k*n)*(4*w) := by ring
        _ ≤ (k*n)*(g*n) := Nat.mul_le_mul_left (k*n) hwide
        _ = k*g*n^2 := by ring
    have hY : 4*(2*k*n^2) ≤ k*g*n^2 := by
      calc
        4*(2*k*n^2) = (k*n^2)*8 := by ring
        _ ≤ (k*n^2)*g := Nat.mul_le_mul_left (k*n^2) (by omega)
        _ = k*g*n^2 := by ring
    have hZ : 4*(9*p*n^2*g) ≤ 2*(k*g*n^2) := by
      rw [hk]
      calc
        4*(9*p*n^2*g) = (p*g*n^2)*36 := by ring
        _ ≤ (p*g*n^2)*(2*g) := Nat.mul_le_mul_left (p*g*n^2) (by omega)
        _ = 2*(p*g*g*n^2) := by ring
    have hsum4 : 4*(k*w*n+2*k*n^2+9*p*n^2*g) ≤ 4*(k*g*n^2) := by
      calc
        4*(k*w*n+2*k*n^2+9*p*n^2*g) =
            4*(k*w*n)+4*(2*k*n^2)+4*(9*p*n^2*g) := by ring
        _ ≤ k*g*n^2+k*g*n^2+2*(k*g*n^2) :=
          Nat.add_le_add (Nat.add_le_add hX hY) hZ
        _ = 4*(k*g*n^2) := by omega
    have hsum : k*w*n+2*k*n^2+9*p*n^2*g ≤ k*g*n^2 :=
      Nat.le_of_mul_le_mul_left hsum4 (by decide : 0 < 4)
    calc
      k*w*n+2*k*n^2+9*p*n^2*g ≤ k*g*n^2 := hsum
      _ ≤ 2*(k*g*n^2) := Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
      _ = 2*k*g*n^2 := by ring
  have hlast : 18*l*p*J*n*g ≤ 40*l*N*g := by
    calc
      18*l*p*J*n*g = (18*l*g)*(p*J*n) := by ring
      _ ≤ (18*l*g)*(2*M) := Nat.mul_le_mul_left (18*l*g) hcancel
      _ = (36*l*M)*g := by ring
      _ ≤ (40*l*N)*g := Nat.mul_le_mul_right g (by
        calc
          36*l*M ≤ 36*l*N := Nat.mul_le_mul_left (36*l) hM
          _ ≤ 40*l*N := Nat.mul_le_mul_right N (by omega))
      _ = 40*l*N*g := by ring
  have htotal : p*J*n^2*g+9*p*n^2*g ≤
      M*n*g+2*k*n^2*g+40*l*N*g := by
    calc
      p*J*n^2*g+9*p*n^2*g ≤
          (M*n*g+k*w*n+2*k*n^2+18*l*p*J*n*g)+9*p*n^2*g :=
            Nat.add_le_add_right hmid _
      _ = M*n*g+(k*w*n+2*k*n^2+9*p*n^2*g)+18*l*p*J*n*g := by ring
      _ ≤ M*n*g+2*k*g*n^2+40*l*N*g := by
        exact Nat.add_le_add (Nat.add_le_add_left htail (M*n*g)) hlast
      _ = M*n*g+2*k*n^2*g+40*l*N*g := by ring
  have hsecond : (p*J+9*p)*n^2 ≤ M*n+2*k*n^2+40*l*N := by
    have hscaled : ((p*J+9*p)*n^2)*g ≤ (M*n+2*k*n^2+40*l*N)*g := by
      calc
        ((p*J+9*p)*n^2)*g = p*J*n^2*g+9*p*n^2*g := by ring
        _ ≤ M*n*g+2*k*n^2*g+40*l*N*g := htotal
        _ = (M*n+2*k*n^2+40*l*N)*g := by ring
    exact Nat.le_of_mul_le_mul_right hscaled hgpos
  exact ⟨by simpa [M] using hfirst, by simpa [M] using hsecond⟩

end SuperlinearMcsp.RowClass
