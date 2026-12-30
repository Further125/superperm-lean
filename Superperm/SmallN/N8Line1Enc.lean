import LowerBounds.SModel
import Superperm.SmallN.N8Line1Match
/-!
# `n = 8` Line 1 Bitwise Word Encoding & History Invariant Bridge
Pure-kernel bridge between `SuperpermLowerBounds.S` (`PermW 8`, `doorW`, `~r`, `relab`)
and the 24-bit octal word operations (`enc8`, `seam8`, `blkOf`, `rot7`, `inv32`, `compose21`,
`restoreP7`, `EntCollFast`, `EntCollSlow`) used by `N8Line1Local`, `N8Line1Dict`, `N8Line1Match`,
and `N8Line1Core`.
-/
set_option maxRecDepth 200000
set_option linter.unusedVariables false
namespace Superperm.SmallN.N8Line1Enc
open SuperpermLowerBounds
open SuperpermLowerBounds.S
open Superperm.SmallN.N8Line1Local
open Superperm.SmallN.N8Line1Dict
open Superperm.SmallN.N8Line1Match
def enc8 (w:List ℕ):ℕ:=
  w.foldl (fun acc a=>acc*8+(a - 1)) 0
def pack8 (b0 b1 b2 b3 b4 b5 b6 b7:ℕ):ℕ:=
  (((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7)
theorem enc8_eight (a0 a1 a2 a3 a4 a5 a6 a7:ℕ) :
    enc8 [a0,a1,a2,a3,a4,a5,a6,a7] =
      pack8 (a0 - 1) (a1 - 1) (a2 - 1) (a3 - 1) (a4 - 1) (a5 - 1) (a6 - 1) (a7 - 1):=by
  simp [enc8,pack8]
theorem pack8_lt {b0 b1 b2 b3 b4 b5 b6 b7:ℕ}
    (h0:b0<8) (h1:b1<8) (h2:b2<8) (h3:b3<8)
    (h4:b4<8) (h5:b5<8) (h6:b6<8) (h7:b7<8) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7<2^24:=by
  unfold pack8;omega
theorem permW8_decomp {w:List ℕ} (hw:PermW 8 w) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7:ℕ,
      b0<8/\b1<8/\b2<8/\b3<8/\b4<8/\b5<8/\b6<8/\b7<8 ∧
      w=[b0+1,b1+1,b2+1,b3+1,b4+1,b5+1,b6+1,b7+1] ∧
      [b0,b1,b2,b3,b4,b5,b6,b7].Nodup ∧
      b0+b1+b2+b3+b4+b5+b6+b7=28:=by
  rcases hw with ⟨hnd,hlen,hmem⟩
  match w with
  | [a0,a1,a2,a3,a4,a5,a6,a7] =>
    have hr:∀ a∈[a0,a1,a2,a3,a4,a5,a6,a7],1 ≤ a/\a ≤ 8:=fun a ha=>(hmem a).mp ha
    have h0:=hr a0 (by simp);have h1:=hr a1 (by simp)
    have h2:=hr a2 (by simp);have h3:=hr a3 (by simp)
    have h4:=hr a4 (by simp);have h5:=hr a5 (by simp)
    have h6:=hr a6 (by simp);have h7:=hr a7 (by simp)
    refine ⟨a0 - 1,a1 - 1,a2 - 1,a3 - 1,a4 - 1,a5 - 1,a6 - 1,a7 - 1,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩
    · simp only [List.cons.injEq,and_true];omega
    · have hnd':([a0,a1,a2,a3,a4,a5,a6,a7].map (· - 1)).Nodup:=by
        refine hnd.map_on ?_
        intro x hx y hy hxy
        have hx':=hr x hx;have hy':=hr y hy;omega
      simpa using hnd'
    · have hperm:[a0,a1,a2,a3,a4,a5,a6,a7].Perm [1,2,3,4,5,6,7,8]:=by
        refine (List.perm_ext_iff_of_nodup hnd (by decide)).mpr ?_
        intro a;rw [hmem a]
        have:a∈([1,2,3,4,5,6,7,8]:List ℕ)<->1<=a/\a<=8:=by
          simp only [List.mem_cons,List.not_mem_nil,or_false];omega
        exact this.symm
      have hsum:=hperm.sum_eq
      simp only [List.sum_cons,List.sum_nil,add_zero] at hsum
      omega
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_]
  | [_,_,_,_,_,_] | [_,_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_ =>
    simp at hlen
theorem permW8_digits {w:List ℕ} (hw:PermW 8 w) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7:ℕ,
      b0<8/\b1<8/\b2<8/\b3<8/\b4<8/\b5<8/\b6<8/\b7<8 ∧
      w=[b0+1,b1+1,b2+1,b3+1,b4+1,b5+1,b6+1,b7+1]:=by
  rcases permW8_decomp hw with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,hw',_,_⟩
  exact ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,hw'⟩
theorem enc8_lt_of_permW {w:List ℕ} (hw:PermW 8 w):enc8 w<2^24:=by
  rcases permW8_digits hw with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,rfl⟩
  simpa [enc8_eight] using pack8_lt h0 h1 h2 h3 h4 h5 h6 h7
theorem pack8_inj {b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7:ℕ}
    (hb0:b0<8) (hb1:b1<8) (hb2:b2<8) (hb3:b3<8)
    (hb4:b4<8) (hb5:b5<8) (hb6:b6<8) (hb7:b7<8)
    (hc0:c0<8) (hc1:c1<8) (hc2:c2<8) (hc3:c3<8)
    (hc4:c4<8) (hc5:c5<8) (hc6:c6<8) (hc7:c7<8)
    (heq:pack8 b0 b1 b2 b3 b4 b5 b6 b7=pack8 c0 c1 c2 c3 c4 c5 c6 c7) :
    b0=c0/\b1=c1/\b2=c2/\b3=c3/\b4=c4/\b5=c5/\b6=c6/\b7=c7:=by
  unfold pack8 at heq;omega
theorem enc8_inj {u v:List ℕ} (hu:PermW 8 u) (hv:PermW 8 v) (h:enc8 u=enc8 v):u=v:=by
  rcases permW8_digits hu with ⟨b0,b1,b2,b3,b4,b5,b6,b7,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,rfl⟩
  rcases permW8_digits hv with ⟨c0,c1,c2,c3,c4,c5,c6,c7,hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7,rfl⟩
  simp only [enc8_eight,Nat.add_sub_cancel] at h
  have ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩:=pack8_inj hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 h
  subst e0;subst e1;subst e2;subst e3;subst e4;subst e5;subst e6;subst e7;rfl
private theorem testBit_mul_two_pow_add {a b k i:ℕ} (hb:b<2^k) :
    (a*2^k+b).testBit i=if i<k then b.testBit i else a.testBit (i - k):=by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi:i<k
  · simp only [hi,↓reduceIte]
    have hpow:2^k=2^i*(2*2^(k - i - 1)):=by
      rw [←Nat.pow_succ',← Nat.pow_add];congr 1;omega
    have h1:(a*2^k+b) / 2^i=2*(a*2^(k - i - 1))+b / 2^i:=by
      have hmul:a*2^k=2^i*(2*(a*2^(k - i - 1))):=by
        rw [hpow,← Nat.mul_assoc,Nat.mul_comm a (2^i),Nat.mul_assoc]
        congr 1;rw [←Nat.mul_assoc,Nat.mul_comm a 2,Nat.mul_assoc]
      rw [hmul,Nat.mul_add_div (Nat.pow_pos (by omega))]
    rw [h1,Nat.mul_add_mod]
  · simp only [hi,↓reduceIte]
    have hpow:2^i=2^k*2^(i - k):=by rw [←Nat.pow_add,Nat.add_sub_of_le (by omega)]
    rw [hpow,← Nat.div_div_eq_div_mul,Nat.mul_comm a (2^k),Nat.mul_add_div (Nat.pow_pos (by omega)),
        Nat.div_eq_of_lt hb,Nat.add_zero]
private theorem lor_shiftLeft_eq_add {a b k:ℕ} (hb:b<2^k) :
    Nat.lor (Nat.shiftLeft a k) b=a*2^k+b:=by
  apply Nat.eq_of_testBit_eq;intro i
  change ((a <<< k) ||| b).testBit i=(a*2^k+b).testBit i
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,testBit_mul_two_pow_add hb]
  by_cases hi:i<k
  · have hge:¬ k<=i:=by omega
    simp [hi,hge]
  · have hge:k<=i:=by omega
    have hbf:b.testBit i=false:=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hge))
    simp [hi,hge,hbf]
private theorem lor_sh_eq_add {a b k:ℕ} (hb:b<2^k) :
    Nat.lor (Nat.shiftLeft a k) b=a*2^k+b:=lor_shiftLeft_eq_add hb
private theorem land_pow_sub_one (x k:ℕ):Nat.land x (2^k - 1)=x%2^k:=
  Nat.and_two_pow_sub_one_eq_mod x k
private theorem shiftRight_eq_div (x k:ℕ):Nat.shiftRight x k=x / 2^k:=
  Nat.shiftRight_eq_div_pow x k
private theorem shiftLeft_eq_mul (x k:ℕ):Nat.shiftLeft x k=x*2^k:=
  Nat.shiftLeft_eq x k
def seam8W (y:List ℕ) (ek:ℕ):List ℕ:=
  match y with
  | [a,b,c,d,e,f,g,h] =>
    match ek with
    | 0=>[d,e,f,g,h,a,b,c]
    | 1=>[d,e,f,g,h,a,c,b]
    | 2=>[d,e,f,g,h,b,a,c]
    | 3=>[d,e,f,g,h,b,c,a]
    | 4=>[d,e,f,g,h,c,a,b]
    | _=>[d,e,f,g,h,c,b,a]
  | _=>y
def seam5W (y:List ℕ):List ℕ:=seam8W y 5
def unseam5W (p:List ℕ):List ℕ:=
  match p with
  | [d,e,f,g,h,c,b,a]=>[a,b,c,d,e,f,g,h]
  | _=>p
def pieceBlkW (p:List ℕ):ℕ->List ℕ
  | 0=>p
  | s+1=>doorW ((pieceBlkW p s).rotate 7)
def stepZ1W (y:List ℕ):List ℕ:=(pieceBlkW (seam5W y) 6).rotate 7
def stepZPowW:ℕ->List ℕ->List ℕ
  | 0,y=>y
  | k+1,y=>stepZPowW k (stepZ1W y)
theorem exc8_enc8 {w:List ℕ} (hw:PermW 8 w):exc8 (enc8 w)=enc8 (w.rotate 7):=by
  rcases permW8_digits hw with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,rfl⟩
  simp only [List.rotate_cons_succ,List.rotate_zero,List.cons_append,List.nil_append,
    enc8_eight,Nat.add_sub_cancel]
  unfold exc8 pack8
  rw [show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one,shiftRight_eq_div,
      lor_shiftLeft_eq_add (by omega)]
  omega
theorem doorc8_enc8 {w:List ℕ} (hw:PermW 8 w):doorc8 (enc8 w)=enc8 (doorW w):=by
  rcases permW8_digits hw with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,rfl⟩
  simp only [doorW,List.drop_succ_cons,List.drop_zero,List.getD_cons_succ,List.getD_cons_zero,
    List.cons_append,List.nil_append,enc8_eight,Nat.add_sub_cancel]
  unfold doorc8 pack8
  rw [show (0x3ffff:ℕ)=2^18 - 1 by decide,show (7:ℕ)=2^3 - 1 by decide,
      land_pow_sub_one,land_pow_sub_one,shiftRight_eq_div,shiftRight_eq_div]
  have hinner:Nat.lor (Nat.shiftLeft ((((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7) / 2^18%2^3) 3)
      ((((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7) / 2^21)=b1*8+b0:=by
    rw [lor_shiftLeft_eq_add (by omega)];omega
  rw [hinner,lor_shiftLeft_eq_add (by omega)]
  omega
theorem seam8_enc8 {y:List ℕ} (hy:PermW 8 y) (ek:ℕ) :
    seam8 (enc8 y) ek=enc8 (seam8W y ek):=by
  rcases permW8_digits hy with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,rfl⟩
  have hl3:∀ x y z:ℕ,x<8->y<8->z<8 →
      Nat.lor (Nat.shiftLeft x 6) (Nat.lor (Nat.shiftLeft y 3) z)=(x*8+y)*8+z:=fun x y z hx hy hz=>by
    rw [lor_shiftLeft_eq_add (k:=3) (by omega),lor_shiftLeft_eq_add (k:=6) (by omega)];omega
  unfold seam8 seam8W
  rw [enc8_eight]
  simp only [Nat.add_sub_cancel]
  unfold pack8
  rw [show (0x7fff:ℕ)=2^15 - 1 by decide,show (7:ℕ)=2^3 - 1 by decide,
      land_pow_sub_one,land_pow_sub_one,land_pow_sub_one,
      shiftRight_eq_div,shiftRight_eq_div,shiftRight_eq_div]
  have ha:(((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7) / 2^21=b0:=by omega
  have hb:(((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7) / 2^18%2^3=b1:=by omega
  have hc:(((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7) / 2^15%2^3=b2:=by omega
  have hlo:(((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7)%2^15 =
      ((((b3*8+b4)*8+b5)*8+b6)*8+b7):=by omega
  have hble_f:∀ a b,b<a->Nat.ble a b=false:=fun a b h=>by
    cases hb:Nat.ble a b with | false=>rfl | true=>exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
  have hbeq_f:∀ a b,a≠b->Nat.beq a b=false:=fun a b h=>by
    cases hb:Nat.beq a b with | false=>rfl | true=>exact absurd (Nat.eq_of_beq_eq_true hb) h
  rw [ha,hb,hc,hlo]
  match ek with
  | 0 =>
    change Nat.lor (Nat.shiftLeft _ 9) (Nat.lor (Nat.shiftLeft b0 6) (Nat.lor (Nat.shiftLeft b1 3) b2)) =
      enc8 [b3+1,b4+1,b5+1,b6+1,b7+1,b0+1,b1+1,b2+1]
    rw [enc8_eight];simp only [Nat.add_sub_cancel];unfold pack8;rw [hl3 _ _ _ h0 h1 h2,lor_shiftLeft_eq_add (by omega)];omega
  | 1 =>
    change Nat.lor (Nat.shiftLeft _ 9) (Nat.lor (Nat.shiftLeft b0 6) (Nat.lor (Nat.shiftLeft b2 3) b1)) =
      enc8 [b3+1,b4+1,b5+1,b6+1,b7+1,b0+1,b2+1,b1+1]
    rw [enc8_eight];simp only [Nat.add_sub_cancel];unfold pack8;rw [hl3 _ _ _ h0 h2 h1,lor_shiftLeft_eq_add (by omega)];omega
  | 2 =>
    change Nat.lor (Nat.shiftLeft _ 9) (Nat.lor (Nat.shiftLeft b1 6) (Nat.lor (Nat.shiftLeft b0 3) b2)) =
      enc8 [b3+1,b4+1,b5+1,b6+1,b7+1,b1+1,b0+1,b2+1]
    rw [enc8_eight];simp only [Nat.add_sub_cancel];unfold pack8;rw [hl3 _ _ _ h1 h0 h2,lor_shiftLeft_eq_add (by omega)];omega
  | 3 =>
    change Nat.lor (Nat.shiftLeft _ 9) (Nat.lor (Nat.shiftLeft b1 6) (Nat.lor (Nat.shiftLeft b2 3) b0)) =
      enc8 [b3+1,b4+1,b5+1,b6+1,b7+1,b1+1,b2+1,b0+1]
    rw [enc8_eight];simp only [Nat.add_sub_cancel];unfold pack8;rw [hl3 _ _ _ h1 h2 h0,lor_shiftLeft_eq_add (by omega)];omega
  | 4 =>
    change Nat.lor (Nat.shiftLeft _ 9) (Nat.lor (Nat.shiftLeft b2 6) (Nat.lor (Nat.shiftLeft b0 3) b1)) =
      enc8 [b3+1,b4+1,b5+1,b6+1,b7+1,b2+1,b0+1,b1+1]
    rw [enc8_eight];simp only [Nat.add_sub_cancel];unfold pack8;rw [hl3 _ _ _ h2 h0 h1,lor_shiftLeft_eq_add (by omega)];omega
  | n+5 =>
    rw [hble_f (n+5) 2 (by omega),hble_f (n+5) 4 (by omega)]
    change Nat.lor (Nat.shiftLeft _ 9) (Nat.lor (Nat.shiftLeft b2 6) (Nat.lor (Nat.shiftLeft b1 3) b0)) =
      enc8 [b3+1,b4+1,b5+1,b6+1,b7+1,b2+1,b1+1,b0+1]
    rw [enc8_eight];simp only [Nat.add_sub_cancel];unfold pack8;rw [hl3 _ _ _ h2 h1 h0,lor_shiftLeft_eq_add (by omega)];omega
theorem seam5_enc8 {y:List ℕ} (hy:PermW 8 y):seam5 (enc8 y)=enc8 (seam5W y):=by
  rcases permW8_digits hy with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,rfl⟩
  unfold seam5 seam5W seam8W
  simp only [enc8_eight,Nat.add_sub_cancel]
  unfold pack8
  rw [show (0x7fff:ℕ)=2^15 - 1 by decide,show (7:ℕ)=2^3 - 1 by decide,
      land_pow_sub_one,land_pow_sub_one,land_pow_sub_one,
      shiftRight_eq_div,shiftRight_eq_div,shiftRight_eq_div]
  have ha:(((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7) / 2^21=b0:=by omega
  have hb:(((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7) / 2^18%2^3=b1:=by omega
  have hc:(((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7) / 2^15%2^3=b2:=by omega
  have hlo:(((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7)%2^15 =
      ((((b3*8+b4)*8+b5)*8+b6)*8+b7):=by omega
  rw [ha,hb,hc,hlo,lor_shiftLeft_eq_add (k:=3) (by omega),lor_shiftLeft_eq_add (k:=6) (by omega),
      lor_shiftLeft_eq_add (k:=9) (by omega)]
  omega
theorem unseam5_enc8 {p:List ℕ} (hp:PermW 8 p):unseam5 (enc8 p)=enc8 (unseam5W p):=by
  rcases permW8_digits hp with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,rfl⟩
  unfold unseam5 unseam5W
  simp only [enc8_eight,Nat.add_sub_cancel]
  unfold pack8
  rw [show (0x7fff:ℕ)=2^15 - 1 by decide,show (7:ℕ)=2^3 - 1 by decide,
      land_pow_sub_one,land_pow_sub_one,land_pow_sub_one,land_pow_sub_one,
      shiftRight_eq_div,shiftRight_eq_div,shiftRight_eq_div]
  have ha:(((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7)%2^3=b7:=by omega
  have hb:(((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7) / 2^3%2^3=b6:=by omega
  have hc:(((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7) / 2^6%2^3=b5:=by omega
  have hhi:(((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7) / 2^9%2^15 =
      ((((b0*8+b1)*8+b2)*8+b3)*8+b4):=by omega
  rw [ha,hb,hc,hhi,lor_shiftLeft_eq_add (k:=15) (by omega),lor_shiftLeft_eq_add (k:=18) (by omega),
      lor_shiftLeft_eq_add (k:=21) (by omega)]
  omega
theorem seam5W_unseam5W {p:List ℕ} (hp:PermW 8 p):seam5W (unseam5W p)=p:=by
  rcases permW8_decomp hp with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_,_⟩;rfl
theorem unseam5W_seam5W {y:List ℕ} (hy:PermW 8 y):unseam5W (seam5W y)=y:=by
  rcases permW8_decomp hy with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_,_⟩;rfl
theorem permW_seam8W {y:List ℕ} (hy:PermW 8 y) (ek:ℕ):PermW 8 (seam8W y ek):=by
  rcases permW8_digits hy with ⟨b0,b1,b2,b3,b4,b5,b6,b7,_,_,_,_,_,_,_,_,rfl⟩
  have hperm:∀ l:List ℕ,[b0+1,b1+1,b2+1,b3+1,b4+1,b5+1,b6+1,b7+1].Perm l->PermW 8 l:=by
    intro l hp
    exact ⟨hp.nodup_iff.mp hy.1,hp.length_eq.symm.trans hy.2.1,fun a=>by rw [←hp.mem_iff];exact hy.2.2 a⟩
  apply hperm
  unfold seam8W
  match ek with
  | 0 | 1 | 2 | 3 | 4 | _+5 =>
    dsimp only
    apply List.Perm.trans (l₂:=[b3+1,b4+1,b5+1,b6+1,b7+1]++[b0+1,b1+1,b2+1])
    · change ([b0+1,b1+1,b2+1]++[b3+1,b4+1,b5+1,b6+1,b7+1]).Perm _
      exact List.perm_append_comm
    · change ([b3+1,b4+1,b5+1,b6+1,b7+1]++_).Perm ([b3+1,b4+1,b5+1,b6+1,b7+1]++_)
      apply List.Perm.append_left
      first
      | exact List.Perm.refl _
      | exact List.Perm.cons _ (List.Perm.swap _ _ _)
      | exact List.Perm.swap _ _ _
      | exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
      | exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
      | exact (List.Perm.swap _ _ _).trans ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
theorem permW_unseam5W {p:List ℕ} (hp:PermW 8 p):PermW 8 (unseam5W p):=by
  rcases permW8_digits hp with ⟨b0,b1,b2,b3,b4,b5,b6,b7,_,_,_,_,_,_,_,_,rfl⟩
  have hperm:[b0+1,b1+1,b2+1,b3+1,b4+1,b5+1,b6+1,b7+1].Perm
      [b7+1,b6+1,b5+1,b0+1,b1+1,b2+1,b3+1,b4+1]:=by
    apply List.Perm.trans (l₂:=[b5+1,b6+1,b7+1]++[b0+1,b1+1,b2+1,b3+1,b4+1])
    · change ([b0+1,b1+1,b2+1,b3+1,b4+1]++[b5+1,b6+1,b7+1]).Perm _
      exact List.perm_append_comm
    · change ([b5+1,b6+1,b7+1]++[b0+1,b1+1,b2+1,b3+1,b4+1]).Perm
        ([b7+1,b6+1,b5+1]++[b0+1,b1+1,b2+1,b3+1,b4+1])
      apply List.Perm.append_right
      exact (List.Perm.swap _ _ _).trans ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
  unfold unseam5W
  exact ⟨hperm.nodup_iff.mp hp.1,hperm.length_eq.symm.trans hp.2.1,
    fun a=>by rw [←hperm.mem_iff];exact hp.2.2 a⟩
theorem rotate7_eight (a0 a1 a2 a3 a4 a5 a6 a7:ℕ) :
    [a0,a1,a2,a3,a4,a5,a6,a7].rotate 7=[a7,a0,a1,a2,a3,a4,a5,a6]:=by
  simp [List.rotate_cons_succ]
theorem doorW_eight (a0 a1 a2 a3 a4 a5 a6 a7:ℕ) :
    doorW [a0,a1,a2,a3,a4,a5,a6,a7]=[a2,a3,a4,a5,a6,a7,a1,a0]:=rfl
theorem pieceBlkW_eval (a0 a1 a2 a3 a4 a5 a6 a7:ℕ) :
    pieceBlkW [a0,a1,a2,a3,a4,a5,a6,a7] 0=[a0,a1,a2,a3,a4,a5,a6,a7] ∧
    pieceBlkW [a0,a1,a2,a3,a4,a5,a6,a7] 1=[a1,a2,a3,a4,a5,a6,a0,a7] ∧
    pieceBlkW [a0,a1,a2,a3,a4,a5,a6,a7] 2=[a2,a3,a4,a5,a6,a0,a1,a7] ∧
    pieceBlkW [a0,a1,a2,a3,a4,a5,a6,a7] 3=[a3,a4,a5,a6,a0,a1,a2,a7] ∧
    pieceBlkW [a0,a1,a2,a3,a4,a5,a6,a7] 4=[a4,a5,a6,a0,a1,a2,a3,a7] ∧
    pieceBlkW [a0,a1,a2,a3,a4,a5,a6,a7] 5=[a5,a6,a0,a1,a2,a3,a4,a7] ∧
    pieceBlkW [a0,a1,a2,a3,a4,a5,a6,a7] 6=[a6,a0,a1,a2,a3,a4,a5,a7]:=by
  simp [pieceBlkW,doorW_eight]
theorem stepZ1W_eight (a0 a1 a2 a3 a4 a5 a6 a7:ℕ) :
    stepZ1W [a0,a1,a2,a3,a4,a5,a6,a7]=[a0,a1,a3,a4,a5,a6,a7,a2]:=by
  change (pieceBlkW [a3,a4,a5,a6,a7,a2,a1,a0] 6).rotate 7=_
  rw [(pieceBlkW_eval _ _ _ _ _ _ _ _).2.2.2.2.2.2,rotate7_eight]
theorem permW_pieceBlkW {p:List ℕ} (hp:PermW 8 p) {s:ℕ} (hs:s<7) :
    PermW 8 (pieceBlkW p s):=by
  rcases permW8_digits hp with ⟨b0,b1,b2,b3,b4,b5,b6,b7,_,_,_,_,_,_,_,_,rfl⟩
  have hmk:∀ l:List ℕ,[b0+1,b1+1,b2+1,b3+1,b4+1,b5+1,b6+1,b7+1].Perm l->PermW 8 l:=
    fun l h=>⟨h.nodup_iff.mp hp.1,h.length_eq.symm.trans hp.2.1,fun a=>by rw [←h.mem_iff];exact hp.2.2 a⟩
  have hev:=pieceBlkW_eval (b0+1) (b1+1) (b2+1) (b3+1) (b4+1) (b5+1) (b6+1) (b7+1)
  match s with
  | 0=>exact hp
  | 1=>rw [hev.2.1];exact hmk _ (by change ([b0+1]++[b1+1,b2+1,b3+1,b4+1,b5+1,b6+1]++[b7+1]).Perm ([b1+1,b2+1,b3+1,b4+1,b5+1,b6+1]++[b0+1]++[b7+1]);exact List.Perm.append_right _ List.perm_append_comm)
  | 2=>rw [hev.2.2.1];exact hmk _ (by change ([b0+1,b1+1]++[b2+1,b3+1,b4+1,b5+1,b6+1]++[b7+1]).Perm ([b2+1,b3+1,b4+1,b5+1,b6+1]++[b0+1,b1+1]++[b7+1]);exact List.Perm.append_right _ List.perm_append_comm)
  | 3=>rw [hev.2.2.2.1];exact hmk _ (by change ([b0+1,b1+1,b2+1]++[b3+1,b4+1,b5+1,b6+1]++[b7+1]).Perm ([b3+1,b4+1,b5+1,b6+1]++[b0+1,b1+1,b2+1]++[b7+1]);exact List.Perm.append_right _ List.perm_append_comm)
  | 4=>rw [hev.2.2.2.2.1];exact hmk _ (by change ([b0+1,b1+1,b2+1,b3+1]++[b4+1,b5+1,b6+1]++[b7+1]).Perm ([b4+1,b5+1,b6+1]++[b0+1,b1+1,b2+1,b3+1]++[b7+1]);exact List.Perm.append_right _ List.perm_append_comm)
  | 5=>rw [hev.2.2.2.2.2.1];exact hmk _ (by change ([b0+1,b1+1,b2+1,b3+1,b4+1]++[b5+1,b6+1]++[b7+1]).Perm ([b5+1,b6+1]++[b0+1,b1+1,b2+1,b3+1,b4+1]++[b7+1]);exact List.Perm.append_right _ List.perm_append_comm)
  | 6=>rw [hev.2.2.2.2.2.2];exact hmk _ (by change ([b0+1,b1+1,b2+1,b3+1,b4+1,b5+1]++[b6+1]++[b7+1]).Perm ([b6+1]++[b0+1,b1+1,b2+1,b3+1,b4+1,b5+1]++[b7+1]);exact List.Perm.append_right _ List.perm_append_comm)
  | _+7=>omega
theorem blkOf_enc8 {p:List ℕ} (hp:PermW 8 p) {s:ℕ} (hs:s<7) :
    blkOf (enc8 p) s=enc8 (pieceBlkW p s):=by
  rcases permW8_digits hp with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,rfl⟩
  have hev:=pieceBlkW_eval (b0+1) (b1+1) (b2+1) (b3+1) (b4+1) (b5+1) (b6+1) (b7+1)
  set top:=(((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6
  have htop:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 8=top:=by unfold pack8;dsimp only [top];omega
  have hlo:pack8 b0 b1 b2 b3 b4 b5 b6 b7%8=b7:=by unfold pack8;omega
  have ht3:top / 2^3=((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5:=by dsimp only [top];omega
  have ht6:top / 2^6=(((b0*8+b1)*8+b2)*8+b3)*8+b4:=by dsimp only [top];omega
  have ht9:top / 2^9=((b0*8+b1)*8+b2)*8+b3:=by dsimp only [top];omega
  have ht12:top / 2^12=(b0*8+b1)*8+b2:=by dsimp only [top];omega
  have ht15:top / 2^15=b0*8+b1:=by dsimp only [top];omega
  have ht18:top / 2^18=b0:=by dsimp only [top];omega
  have ht21:top / 2^21=0:=by dsimp only [top];omega
  unfold blkOf
  rw [enc8_eight];simp only [Nat.add_sub_cancel]
  simp only [show (7:ℕ)=2^3 - 1 by decide,show (0x1fffff:ℕ)=2^21 - 1 by decide,
      land_pow_sub_one,shiftRight_eq_div]
  rw [show (2^3:ℕ)=8 by decide,htop,hlo]
  have hmod21:∀ a b:ℕ,b<2^21->(a*2^21+b)%2^21=b:=fun a b hb=>by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]
  match s with
  | 0 =>
    rw [hev.1,enc8_eight];simp only [Nat.add_sub_cancel]
    change Nat.lor (Nat.shiftLeft ((Nat.lor (Nat.shiftLeft top 0) (top / 2^21))%2^21) 3) b7=_
    rw [ht21,show Nat.shiftLeft top 0=top from by rw [shiftLeft_eq_mul];omega,
        show Nat.lor top 0=top from Nat.or_zero top,
        Nat.mod_eq_of_lt (by dsimp only [top];clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega),
        lor_shiftLeft_eq_add (k:=3) (by omega)]
    unfold pack8;dsimp only [top];clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega
  | 1 =>
    rw [hev.2.1,enc8_eight];simp only [Nat.add_sub_cancel]
    change Nat.lor (Nat.shiftLeft ((Nat.lor (Nat.shiftLeft top 3) (top / 2^18))%2^21) 3) b7=_
    rw [ht18,lor_shiftLeft_eq_add (a:=top) (k:=3) (by omega),
        show top*2^3+b0=b0*2^21+((((((b1*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b0) by dsimp only [top];clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega,
        hmod21 _ _ (by clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega),
        lor_shiftLeft_eq_add (k:=3) (by omega)]
    unfold pack8;clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega
  | 2 =>
    rw [hev.2.2.1,enc8_eight];simp only [Nat.add_sub_cancel]
    change Nat.lor (Nat.shiftLeft ((Nat.lor (Nat.shiftLeft top 6) (top / 2^15))%2^21) 3) b7=_
    rw [ht15,lor_shiftLeft_eq_add (a:=top) (k:=6) (by omega),
        show top*2^6+(b0*8+b1)=(b0*8+b1)*2^21+((((((b2*8+b3)*8+b4)*8+b5)*8+b6)*8+b0)*8+b1) by dsimp only [top];clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega,
        hmod21 _ _ (by clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega),
        lor_shiftLeft_eq_add (k:=3) (by omega)]
    unfold pack8;clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega
  | 3 =>
    rw [hev.2.2.2.1,enc8_eight];simp only [Nat.add_sub_cancel]
    change Nat.lor (Nat.shiftLeft ((Nat.lor (Nat.shiftLeft top 9) (top / 2^12))%2^21) 3) b7=_
    rw [ht12,lor_shiftLeft_eq_add (a:=top) (k:=9) (by omega),
        show top*2^9+((b0*8+b1)*8+b2)=((b0*8+b1)*8+b2)*2^21+((((((b3*8+b4)*8+b5)*8+b6)*8+b0)*8+b1)*8+b2) by dsimp only [top];clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega,
        hmod21 _ _ (by clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega),
        lor_shiftLeft_eq_add (k:=3) (by omega)]
    unfold pack8;clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega
  | 4 =>
    rw [hev.2.2.2.2.1,enc8_eight];simp only [Nat.add_sub_cancel]
    change Nat.lor (Nat.shiftLeft ((Nat.lor (Nat.shiftLeft top 12) (top / 2^9))%2^21) 3) b7=_
    rw [ht9,lor_shiftLeft_eq_add (a:=top) (k:=12) (by omega),
        show top*2^12+(((b0*8+b1)*8+b2)*8+b3)=(((b0*8+b1)*8+b2)*8+b3)*2^21+((((((b4*8+b5)*8+b6)*8+b0)*8+b1)*8+b2)*8+b3) by dsimp only [top];clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega,
        hmod21 _ _ (by clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega),
        lor_shiftLeft_eq_add (k:=3) (by omega)]
    unfold pack8;clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega
  | 5 =>
    rw [hev.2.2.2.2.2.1,enc8_eight];simp only [Nat.add_sub_cancel]
    change Nat.lor (Nat.shiftLeft ((Nat.lor (Nat.shiftLeft top 15) (top / 2^6))%2^21) 3) b7=_
    rw [ht6,lor_shiftLeft_eq_add (a:=top) (k:=15) (by omega),
        show top*2^15+((((b0*8+b1)*8+b2)*8+b3)*8+b4)=((((b0*8+b1)*8+b2)*8+b3)*8+b4)*2^21+((((((b5*8+b6)*8+b0)*8+b1)*8+b2)*8+b3)*8+b4) by dsimp only [top];clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega,
        hmod21 _ _ (by clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega),
        lor_shiftLeft_eq_add (k:=3) (by omega)]
    unfold pack8;clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega
  | 6 =>
    rw [hev.2.2.2.2.2.2,enc8_eight];simp only [Nat.add_sub_cancel]
    change Nat.lor (Nat.shiftLeft ((Nat.lor (Nat.shiftLeft top 18) (top / 2^3))%2^21) 3) b7=_
    rw [ht3,lor_shiftLeft_eq_add (a:=top) (k:=18) (by omega),
        show top*2^18+(((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)=(((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*2^21+((((((b6*8+b0)*8+b1)*8+b2)*8+b3)*8+b4)*8+b5) by dsimp only [top];clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega,
        hmod21 _ _ (by clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega),
        lor_shiftLeft_eq_add (k:=3) (by omega)]
    unfold pack8;clear htop hlo ht3 ht6 ht9 ht12 ht15 ht18 ht21;omega
  | _+7=>omega
theorem excBlk_enc8 {p:List ℕ} (hp:PermW 8 p) :
    excBlk0 (enc8 p)=enc8 ((pieceBlkW p 0).rotate 7) ∧
    excBlk1 (enc8 p)=enc8 ((pieceBlkW p 1).rotate 7) ∧
    excBlk2 (enc8 p)=enc8 ((pieceBlkW p 2).rotate 7) ∧
    excBlk3 (enc8 p)=enc8 ((pieceBlkW p 3).rotate 7) ∧
    excBlk4 (enc8 p)=enc8 ((pieceBlkW p 4).rotate 7) ∧
    excBlk5 (enc8 p)=enc8 ((pieceBlkW p 5).rotate 7) ∧
    excBlk6 (enc8 p)=enc8 ((pieceBlkW p 6).rotate 7):=by
  rcases permW8_digits hp with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,rfl⟩
  have hev:=pieceBlkW_eval (b0+1) (b1+1) (b2+1) (b3+1) (b4+1) (b5+1) (b6+1) (b7+1)
  rw [hev.1,hev.2.1,hev.2.2.1,hev.2.2.2.1,hev.2.2.2.2.1,hev.2.2.2.2.2.1,hev.2.2.2.2.2.2]
  simp only [rotate7_eight,enc8_eight,Nat.add_sub_cancel]
  have hd3:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^3=(((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6:=by unfold pack8;omega
  have hd6:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^6=((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5:=by unfold pack8;omega
  have hd9:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^9=(((b0*8+b1)*8+b2)*8+b3)*8+b4:=by unfold pack8;omega
  have hd12:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^12=((b0*8+b1)*8+b2)*8+b3:=by unfold pack8;omega
  have hd15:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^15=(b0*8+b1)*8+b2:=by unfold pack8;omega
  have hd18:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^18=b0*8+b1:=by unfold pack8;omega
  have hd21:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^21=b0:=by unfold pack8;omega
  have hm3:pack8 b0 b1 b2 b3 b4 b5 b6 b7%2^3=b7:=by unfold pack8;omega
  unfold excBlk0 excBlk1 excBlk2 excBlk3 excBlk4 excBlk5 excBlk6
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one,shiftRight_eq_div,hm3,hd3,
        lor_shiftLeft_eq_add (k:=21) (by omega)];unfold pack8;omega
  · have h1m:Nat.land (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 0x1ffff8 =
        Nat.shiftLeft (((((b1*8+b2)*8+b3)*8+b4)*8+b5)*8+b6) 3:=by
      have:Nat.land (pack8 b0 b1 b2 b3 b4 b5 b6 b7) (Nat.shiftLeft (2^18 - 1) 3) =
          Nat.shiftLeft (Nat.land (pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^3) (2^18 - 1)) 3:=by
        apply Nat.eq_of_testBit_eq;intro i
        change (_ &&& (_ <<< 3)).testBit i=((_ / 2^3 &&& _) <<< 3).testBit i
        simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_div_two_pow]
        by_cases hi:3<=i
        · simp [hi]
        · simp [hi]
      rw [show (0x1ffff8:ℕ)=Nat.shiftLeft (2^18 - 1) 3 by decide,this,land_pow_sub_one,hd3]
      congr 1;omega
    rw [show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one,hm3,h1m,shiftRight_eq_div,hd21,
        lor_shiftLeft_eq_add (k:=3) (by omega),lor_shiftLeft_eq_add (k:=21) (by omega)]
    unfold pack8;omega
  · simp only [show (7:ℕ)=2^3 - 1 by decide,show (0x7fff:ℕ)=2^15 - 1 by decide,
        land_pow_sub_one,shiftRight_eq_div,hm3,hd3,hd18]
    rw [lor_shiftLeft_eq_add (k:=6) (by omega),lor_shiftLeft_eq_add (k:=21) (by omega)];unfold pack8;omega
  · simp only [show (7:ℕ)=2^3 - 1 by decide,show (0xfff:ℕ)=2^12 - 1 by decide,
        land_pow_sub_one,shiftRight_eq_div,hm3,hd3,hd15]
    rw [lor_shiftLeft_eq_add (k:=9) (by omega),lor_shiftLeft_eq_add (k:=21) (by omega)];unfold pack8;omega
  · simp only [show (7:ℕ)=2^3 - 1 by decide,show (0x1ff:ℕ)=2^9 - 1 by decide,
        land_pow_sub_one,shiftRight_eq_div,hm3,hd3,hd12]
    rw [lor_shiftLeft_eq_add (k:=12) (by omega),lor_shiftLeft_eq_add (k:=21) (by omega)];unfold pack8;omega
  · simp only [show (7:ℕ)=2^3 - 1 by decide,show (0x3f:ℕ)=2^6 - 1 by decide,
        land_pow_sub_one,shiftRight_eq_div,hm3,hd3,hd9]
    rw [lor_shiftLeft_eq_add (k:=15) (by omega),lor_shiftLeft_eq_add (k:=21) (by omega)];unfold pack8;omega
  · simp only [show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one,shiftRight_eq_div,hm3,hd3,hd6]
    rw [lor_shiftLeft_eq_add (k:=18) (by omega),lor_shiftLeft_eq_add (k:=21) (by omega)];unfold pack8;omega
theorem stepZ1_enc8 {y:List ℕ} (hy:PermW 8 y):stepZ1 (enc8 y)=enc8 (stepZ1W y):=by
  rcases permW8_digits hy with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1',h2,h3,h4,h5,h6,h7,rfl⟩
  rw [stepZ1W_eight]
  simp only [enc8_eight,Nat.add_sub_cancel]
  unfold stepZ1
  have htop:Nat.land (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 0xfc0000=Nat.shiftLeft (b0*8+b1) 18:=by
    apply Nat.eq_of_testBit_eq;intro i
    change ((pack8 b0 b1 b2 b3 b4 b5 b6 b7) &&& (63 <<< 18)).testBit i=((b0*8+b1) <<< 18).testBit i
    simp only [Nat.testBit_and,Nat.testBit_shiftLeft]
    by_cases hi:18<=i
    · have hd:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^18=b0*8+b1:=by unfold pack8;omega
      have htb:(pack8 b0 b1 b2 b3 b4 b5 b6 b7).testBit i=(b0*8+b1).testBit (i - 18):=by
        conv_rhs=>rw [←hd]
        rw [Nat.testBit_div_two_pow,Nat.sub_add_cancel hi]
      rw [htb]
      by_cases h6:i - 18<6
      · have h63:∀ k<6,(63:ℕ).testBit k=true:=by decide
        simp [hi,h63 _ h6]
      · have hf1:(63:ℕ).testBit (i - 18)=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide:63<2^6) (Nat.pow_le_pow_right (by omega) (by omega)))
        have hf2:(b0*8+b1).testBit (i - 18)=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega:b0*8+b1<2^6) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hi,hf1,hf2]
    · simp [hi]
  rw [htop,show (0x7fff:ℕ)=2^15 - 1 by decide,show (7:ℕ)=2^3 - 1 by decide]
  simp only [land_pow_sub_one,shiftRight_eq_div]
  have hc:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^15%2^3=b2:=by unfold pack8;omega
  have hlo:pack8 b0 b1 b2 b3 b4 b5 b6 b7%2^15=(((b3*8+b4)*8+b5)*8+b6)*8+b7:=by unfold pack8;omega
  rw [hc,hlo,lor_shiftLeft_eq_add (k:=3) (by omega),lor_shiftLeft_eq_add (k:=18) (by omega)]
  unfold pack8;omega
theorem permW_stepZ1W {y:List ℕ} (hy:PermW 8 y):PermW 8 (stepZ1W y):=
  (permW_pieceBlkW (permW_seam8W hy 5) (by omega)).rotate 7
theorem permW_stepZPowW {y:List ℕ} (hy:PermW 8 y):∀ k,PermW 8 (stepZPowW k y)
  | 0=>hy
  | k+1=>permW_stepZPowW (permW_stepZ1W hy) k
theorem stepZPow_enc8 {y:List ℕ} (hy:PermW 8 y):∀ k,stepZPow k (enc8 y)=enc8 (stepZPowW k y)
  | 0=>rfl
  | k+1=>by
    change stepZPow k (stepZ1 (enc8 y))=enc8 (stepZPowW k (stepZ1W y))
    rw [stepZ1_enc8 hy,stepZPow_enc8 (permW_stepZ1W hy) k]
theorem stepZ_D_enc8 {y:List ℕ} (hy:PermW 8 y) :
    stepZ1D2 (enc8 y)=enc8 ((pieceBlkW (seam5W (stepZPowW 1 y)) 4).rotate 7) ∧
    stepZ1D3 (enc8 y)=enc8 ((pieceBlkW (seam5W (stepZPowW 1 y)) 3).rotate 7) ∧
    stepZ2D2 (enc8 y)=enc8 ((pieceBlkW (seam5W (stepZPowW 2 y)) 4).rotate 7) ∧
    stepZ2D3 (enc8 y)=enc8 ((pieceBlkW (seam5W (stepZPowW 2 y)) 3).rotate 7) ∧
    stepZ3D2 (enc8 y)=enc8 ((pieceBlkW (seam5W (stepZPowW 3 y)) 4).rotate 7) ∧
    stepZ3D3 (enc8 y)=enc8 ((pieceBlkW (seam5W (stepZPowW 3 y)) 3).rotate 7) ∧
    stepZ4D2 (enc8 y)=enc8 ((pieceBlkW (seam5W (stepZPowW 4 y)) 4).rotate 7) ∧
    stepZ4D3 (enc8 y)=enc8 ((pieceBlkW (seam5W (stepZPowW 4 y)) 3).rotate 7):=by
  rcases permW8_digits hy with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,rfl⟩
  have htop:Nat.land (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 0xe00000=Nat.shiftLeft b0 21:=by
    apply Nat.eq_of_testBit_eq;intro i
    change ((pack8 b0 b1 b2 b3 b4 b5 b6 b7) &&& (7 <<< 21)).testBit i=(b0 <<< 21).testBit i
    simp only [Nat.testBit_and,Nat.testBit_shiftLeft]
    by_cases hi:21<=i
    · have hd:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^21=b0:=by unfold pack8;omega
      have htb:(pack8 b0 b1 b2 b3 b4 b5 b6 b7).testBit i=b0.testBit (i - 21):=by
        conv_rhs=>rw [←hd]
        rw [Nat.testBit_div_two_pow,Nat.sub_add_cancel hi]
      rw [htb]
      by_cases h3':i - 21<3
      · have h7':∀ k<3,(7:ℕ).testBit k=true:=by decide
        simp [hi,h7' _ h3']
      · have hf1:(7:ℕ).testBit (i - 21)=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide:7<2^3) (Nat.pow_le_pow_right (by omega) (by omega)))
        have hf2:b0.testBit (i - 21)=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega:b0<2^3) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hi,hf1,hf2]
    · simp [hi]
  have hmid:Nat.land (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 0x3f000=Nat.shiftLeft (b2*8+b3) 12:=by
    apply Nat.eq_of_testBit_eq;intro i
    change ((pack8 b0 b1 b2 b3 b4 b5 b6 b7) &&& (63 <<< 12)).testBit i=((b2*8+b3) <<< 12).testBit i
    simp only [Nat.testBit_and,Nat.testBit_shiftLeft]
    by_cases hi:12<=i
    · by_cases h6:i - 12<6
      · have h63:∀ k<6,(63:ℕ).testBit k=true:=by decide
        have hd:(pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^12)%2^6=b2*8+b3:=by unfold pack8;omega
        have htb:(pack8 b0 b1 b2 b3 b4 b5 b6 b7).testBit i=(b2*8+b3).testBit (i - 12):=by
          conv_rhs=>rw [←hd]
          rw [Nat.testBit_mod_two_pow,decide_eq_true h6,Bool.true_and,Nat.testBit_div_two_pow,Nat.sub_add_cancel hi]
        simp [hi,h63 _ h6,htb]
      · have hf1:(63:ℕ).testBit (i - 12)=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide:63<2^6) (Nat.pow_le_pow_right (by omega) (by omega)))
        have hf2:(b2*8+b3).testBit (i - 12)=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega:b2*8+b3<2^6) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hi,hf1,hf2]
    · simp [hi]
  simp only [stepZPowW,stepZ1W_eight,seam5W,seam8W,pieceBlkW,rotate7_eight,doorW_eight,
    enc8_eight,Nat.add_sub_cancel]
  have hd3:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^3=(((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6:=by unfold pack8;omega
  have hd6:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^6=((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5:=by unfold pack8;omega
  have hd9:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^9=(((b0*8+b1)*8+b2)*8+b3)*8+b4:=by unfold pack8;omega
  have hd12:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^12=((b0*8+b1)*8+b2)*8+b3:=by unfold pack8;omega
  have hd15:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^15=(b0*8+b1)*8+b2:=by unfold pack8;omega
  have hd18:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^18=b0*8+b1:=by unfold pack8;omega
  have hm3:pack8 b0 b1 b2 b3 b4 b5 b6 b7%2^3=b7:=by unfold pack8;omega
  have hm6:pack8 b0 b1 b2 b3 b4 b5 b6 b7%2^6=b6*8+b7:=by unfold pack8;omega
  have hm9:pack8 b0 b1 b2 b3 b4 b5 b6 b7%2^9=(b5*8+b6)*8+b7:=by unfold pack8;omega
  have hm12:pack8 b0 b1 b2 b3 b4 b5 b6 b7%2^12=((b4*8+b5)*8+b6)*8+b7:=by unfold pack8;omega
  unfold stepZ1D2 stepZ1D3 stepZ2D2 stepZ2D3 stepZ3D2 stepZ3D3 stepZ4D2 stepZ4D3
  simp only [htop,hmid,
    show (0xfff:ℕ)=2^12 - 1 by decide,show (0x1ff:ℕ)=2^9 - 1 by decide,
    show (0x3f:ℕ)=2^6 - 1 by decide,show (0x7:ℕ)=2^3 - 1 by decide,
    land_pow_sub_one,shiftRight_eq_div,hd3,hd6,hd9,hd12,hd15,hd18,hm3,hm6,hm9,hm12]
  have hf_12_6:(((b0*8+b1)*8+b2)*8+b3)%2^6=b2*8+b3:=by omega
  have hf_18_3:(b0*8+b1)%2^3=b1:=by omega
  have hf_15_3:((b0*8+b1)*8+b2)%2^3=b2:=by omega
  have hf_3_9:((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)%2^9=(b4*8+b5)*8+b6:=by omega
  have hf_3_6:((((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)%2^6=b5*8+b6:=by omega
  have hf_6_9:(((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)%2^9=(b3*8+b4)*8+b5:=by omega
  have hf_6_6:(((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)%2^6=b4*8+b5:=by omega
  have hf_9_9:((((b0*8+b1)*8+b2)*8+b3)*8+b4)%2^9=(b2*8+b3)*8+b4:=by omega
  have hf_9_6:((((b0*8+b1)*8+b2)*8+b3)*8+b4)%2^6=b3*8+b4:=by omega
  simp only [hf_12_6,hf_18_3,hf_15_3,hf_3_9,hf_3_6,hf_6_9,hf_6_6,hf_9_9,hf_9_6]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [lor_shiftLeft_eq_add (k:=12) (by omega),lor_shiftLeft_eq_add (k:=15) (by omega),lor_shiftLeft_eq_add (k:=21) (by omega)];unfold pack8;omega
  · rw [lor_shiftLeft_eq_add (k:=9) (by omega),lor_shiftLeft_eq_add (k:=12) (by omega),lor_shiftLeft_eq_add (k:=18) (by omega),lor_shiftLeft_eq_add (k:=21) (by omega)];unfold pack8;omega
  · rw [lor_shiftLeft_eq_add (k:=3) (by omega),lor_shiftLeft_eq_add (k:=12) (by omega),lor_shiftLeft_eq_add (k:=15) (by omega),lor_shiftLeft_eq_add (k:=21) (by omega)];unfold pack8;omega
  · rw [lor_shiftLeft_eq_add (k:=9) (by omega),lor_shiftLeft_eq_add (k:=12) (by omega),lor_shiftLeft_eq_add (k:=21) (by omega)];unfold pack8;omega
  · rw [lor_shiftLeft_eq_add (k:=6) (by omega),lor_shiftLeft_eq_add (k:=12) (by omega),lor_shiftLeft_eq_add (k:=15) (by omega),lor_shiftLeft_eq_add (k:=21) (by omega)];unfold pack8;omega
  · rw [lor_shiftLeft_eq_add (k:=3) (by omega),lor_shiftLeft_eq_add (k:=9) (by omega),lor_shiftLeft_eq_add (k:=12) (by omega),lor_shiftLeft_eq_add (k:=21) (by omega)];unfold pack8;omega
  · rw [lor_shiftLeft_eq_add (k:=9) (by omega),lor_shiftLeft_eq_add (k:=12) (by omega),lor_shiftLeft_eq_add (k:=15) (by omega),lor_shiftLeft_eq_add (k:=21) (by omega)];unfold pack8;omega
  · rw [lor_shiftLeft_eq_add (k:=6) (by omega),lor_shiftLeft_eq_add (k:=9) (by omega),lor_shiftLeft_eq_add (k:=12) (by omega),lor_shiftLeft_eq_add (k:=21) (by omega)];unfold pack8;omega
private theorem beq_false_of_ne {a b:ℕ} (h:a≠b):Nat.beq a b=false:=by
  cases hb:Nat.beq a b with
  | false=>rfl
  | true=>exact absurd (Nat.eq_of_beq_eq_true hb) h
theorem rot7_enc8_eq_iff {u v:List ℕ} (hu:PermW 8 u) (hv:PermW 8 v) :
    rot7 (enc8 u)=rot7 (enc8 v)<->u ~r v:=by
  have hrot:∀ w,PermW 8 w->∃ r<8,rot7 (enc8 w)=enc8 (w.rotate r)/\(w.rotate r).headD 0=8:=by
    intro w hw
    rcases permW8_digits hw with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,rfl⟩
    have hmem7:(8:ℕ)∈[b0+1,b1+1,b2+1,b3+1,b4+1,b5+1,b6+1,b7+1]:=(hw.2.2 8).mpr (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem7
    unfold rot7
    simp only [enc8_eight,Nat.add_sub_cancel]
    simp only [show (0x1fffff:ℕ)=2^21 - 1 by decide,show (0x3ffff:ℕ)=2^18 - 1 by decide,
      show (0x7fff:ℕ)=2^15 - 1 by decide,show (0xfff:ℕ)=2^12 - 1 by decide,
      show (0x1ff:ℕ)=2^9 - 1 by decide,show (0x3f:ℕ)=2^6 - 1 by decide,
      show (0x7:ℕ)=2^3 - 1 by decide,land_pow_sub_one,shiftRight_eq_div]
    rw [show (2^3 - 1:ℕ)=7 by decide]
    have hd0:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^21=b0:=by unfold pack8;omega
    have hd1:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^18%2^3=b1:=by unfold pack8;omega
    have hd2:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^15%2^3=b2:=by unfold pack8;omega
    have hd3:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^12%2^3=b3:=by unfold pack8;omega
    have hd4:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^9%2^3=b4:=by unfold pack8;omega
    have hd5:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^6%2^3=b5:=by unfold pack8;omega
    have hd6:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^3%2^3=b6:=by unfold pack8;omega
    have hq3:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^3=(((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5)*8+b6:=by unfold pack8;omega
    have hq6:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^6=((((b0*8+b1)*8+b2)*8+b3)*8+b4)*8+b5:=by unfold pack8;omega
    have hq9:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^9=(((b0*8+b1)*8+b2)*8+b3)*8+b4:=by unfold pack8;omega
    have hq12:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^12=((b0*8+b1)*8+b2)*8+b3:=by unfold pack8;omega
    have hq15:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^15=(b0*8+b1)*8+b2:=by unfold pack8;omega
    have hq18:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^18=b0*8+b1:=by unfold pack8;omega
    have hr3:pack8 b0 b1 b2 b3 b4 b5 b6 b7%2^3=b7:=by unfold pack8;omega
    have hr6:pack8 b0 b1 b2 b3 b4 b5 b6 b7%2^6=b6*8+b7:=by unfold pack8;omega
    have hr9:pack8 b0 b1 b2 b3 b4 b5 b6 b7%2^9=(b5*8+b6)*8+b7:=by unfold pack8;omega
    have hr12:pack8 b0 b1 b2 b3 b4 b5 b6 b7%2^12=((b4*8+b5)*8+b6)*8+b7:=by unfold pack8;omega
    have hr15:pack8 b0 b1 b2 b3 b4 b5 b6 b7%2^15=(((b3*8+b4)*8+b5)*8+b6)*8+b7:=by unfold pack8;omega
    have hr18:pack8 b0 b1 b2 b3 b4 b5 b6 b7%2^18=((((b2*8+b3)*8+b4)*8+b5)*8+b6)*8+b7:=by unfold pack8;omega
    have hr21:pack8 b0 b1 b2 b3 b4 b5 b6 b7%2^21=(((((b1*8+b2)*8+b3)*8+b4)*8+b5)*8+b6)*8+b7:=by unfold pack8;omega
    rw [hd0,hd1,hd2,hd3,hd4,hd5,hd6,hq3,hq6,hq9,hq12,hq15,hq18,hr3,hr6,hr9,hr12,hr15,hr18,hr21]
    by_cases e0:b0=7
    · refine ⟨0,by omega,?_,by simp [e0]⟩
      rw [e0,Nat.beq_refl];rfl
    · rw [beq_false_of_ne e0];dsimp only
      by_cases e1:b1=7
      · refine ⟨1,by omega,?_,by simp [e1]⟩
        rw [e1,Nat.beq_refl];dsimp only
        simp only [List.rotate_cons_succ,List.rotate_zero,List.cons_append,List.nil_append,enc8_eight,Nat.add_sub_cancel]
        unfold pack8;rw [lor_shiftLeft_eq_add (by omega)];omega
      · rw [beq_false_of_ne e1];dsimp only
        by_cases e2:b2=7
        · refine ⟨2,by omega,?_,by simp [e2]⟩
          rw [e2,Nat.beq_refl];dsimp only
          simp only [List.rotate_cons_succ,List.rotate_zero,List.cons_append,List.nil_append,enc8_eight,Nat.add_sub_cancel]
          unfold pack8;rw [lor_shiftLeft_eq_add (by omega)];omega
        · rw [beq_false_of_ne e2];dsimp only
          by_cases e3:b3=7
          · refine ⟨3,by omega,?_,by simp [e3]⟩
            rw [e3,Nat.beq_refl];dsimp only
            simp only [List.rotate_cons_succ,List.rotate_zero,List.cons_append,List.nil_append,enc8_eight,Nat.add_sub_cancel]
            unfold pack8;rw [lor_shiftLeft_eq_add (by omega)];omega
          · rw [beq_false_of_ne e3];dsimp only
            by_cases e4:b4=7
            · refine ⟨4,by omega,?_,by simp [e4]⟩
              rw [e4,Nat.beq_refl];dsimp only
              simp only [List.rotate_cons_succ,List.rotate_zero,List.cons_append,List.nil_append,enc8_eight,Nat.add_sub_cancel]
              unfold pack8;rw [lor_shiftLeft_eq_add (by omega)];omega
            · rw [beq_false_of_ne e4];dsimp only
              by_cases e5:b5=7
              · refine ⟨5,by omega,?_,by simp [e5]⟩
                rw [e5,Nat.beq_refl];dsimp only
                simp only [List.rotate_cons_succ,List.rotate_zero,List.cons_append,List.nil_append,enc8_eight,Nat.add_sub_cancel]
                unfold pack8;rw [lor_shiftLeft_eq_add (by omega)];omega
              · rw [beq_false_of_ne e5];dsimp only
                by_cases e6:b6=7
                · refine ⟨6,by omega,?_,by simp [e6]⟩
                  rw [e6,Nat.beq_refl];dsimp only
                  simp only [List.rotate_cons_succ,List.rotate_zero,List.cons_append,List.nil_append,enc8_eight,Nat.add_sub_cancel]
                  unfold pack8;rw [lor_shiftLeft_eq_add (by omega)];omega
                · rw [beq_false_of_ne e6];dsimp only
                  have e7:b7=7:=by omega
                  refine ⟨7,by omega,?_,by simp [e7]⟩
                  simp only [List.rotate_cons_succ,List.rotate_zero,List.cons_append,List.nil_append,enc8_eight,Nat.add_sub_cancel]
                  unfold pack8;rw [lor_shiftLeft_eq_add (by omega)];omega
  rcases hrot u hu with ⟨ru,_,hru,hhu⟩
  rcases hrot v hv with ⟨rv,_,hrv,hhv⟩
  constructor
  · intro heq
    rw [hru,hrv] at heq
    have h1:=enc8_inj (hu.rotate ru) (hv.rotate rv) heq
    exact List.IsRotated.trans ⟨ru,rfl⟩ (List.IsRotated.symm ⟨rv,h1.symm⟩)
  · intro hrotuv
    have h1:u.rotate ru ~r v.rotate rv:=(List.IsRotated.symm ⟨ru,rfl⟩).trans (hrotuv.trans ⟨rv,rfl⟩)
    rcases h1 with ⟨n,hn⟩
    have hlen:(u.rotate ru).length=8:=(hu.rotate ru).2.1
    have hmod:(u.rotate ru).rotate (n%8)=v.rotate rv:=by
      rw [←hlen,List.rotate_mod];exact hn
    have hnd:=(hu.rotate ru).1
    have hzero:n%8=0:=by
      by_contra hne
      have hlt:n%8<(u.rotate ru).length:=by rw [hlen];exact Nat.mod_lt n (by omega)
      have hget_hd:∀ (l:List ℕ) (hl:0<l.length),l.headD 0=l[0]'hl:=by
        intro l hl;cases l with | nil=>simp at hl | cons a t=>rfl
      have hget0:(u.rotate ru)[0]'(by omega)=8:=(hget_hd (u.rotate ru) (by omega)).symm.trans hhu
      have hgetn:(u.rotate ru)[n%8]'hlt=8:=by
        have hhd:((u.rotate ru).rotate (n%8)).headD 0=8:=by rw [hmod];exact hhv
        have hlenR:0<((u.rotate ru).rotate (n%8)).length:=by rw [List.length_rotate,hlen];omega
        have h0:=(hget_hd _ hlenR).symm.trans hhd
        rw [List.getElem_rotate] at h0
        simpa [Nat.zero_add,Nat.mod_eq_of_lt hlt] using h0
      have hne_el:=(List.nodup_iff_injective_getElem.mp hnd).ne (a₁:=⟨0,by omega⟩) (a₂:=⟨n%8,hlt⟩)
        (by intro h;exact hne (congrArg Fin.val h).symm)
      exact hne_el (hget0.trans hgetn.symm)
    rw [hzero,List.rotate_zero] at hmod
    rw [hru,hrv,hmod]
private theorem nibble_sum_extract :
    ∀ (ps:List (ℕ × ℕ)) (c:ℕ),
      (∀ p∈ps,p.1<8/\p.2<8) →
      (ps.map Prod.snd).Nodup →
      let sum:=ps.foldl (fun acc p=>acc+p.1*16^p.2) 0
      (sum / 16^c)%16 =
        match ps.find? (fun p=>p.2 == c) with
        | some p=>p.1
        | none=>0:=by
  have hfold:∀ (acc:ℕ) (ps:List (ℕ × ℕ)),
      ps.foldl (fun a p=>a+p.1*16^p.2) acc=acc+ps.foldl (fun a p=>a+p.1*16^p.2) 0:=by
    intro acc ps;induction ps generalizing acc with
    | nil=>simp
    | cons p tl ih=>simp only [List.foldl_cons,Nat.zero_add];rw [ih,ih (p.1*16^p.2)];omega
  have hadd_mod:∀ (a b c:ℕ),
      (∀ k,k=c->((a / 16^k)%16=0\/(b / 16^k)%16=0)) →
      (∀ j<c,(a / 16^j)%16+(b / 16^j)%16<16) →
      ((a+b) / 16^c)%16=(a / 16^c)%16+(b / 16^c)%16:=by
    intro a b c
    induction c generalizing a b with
    | zero=>intro h0 _;specialize h0 0 rfl;simp only [Nat.pow_zero,Nat.div_one] at h0 ⊢;omega
    | succ c ih =>
      intro h0 hlt
      have hc0:=hlt 0 (Nat.zero_lt_succ c)
      simp only [Nat.pow_zero,Nat.div_one] at hc0
      have hdiv:(a+b) / 16=a / 16+b / 16:=by omega
      have hpow:16^(c+1)=16*16^c:=by rw [Nat.pow_succ,Nat.mul_comm]
      rw [hpow,← Nat.div_div_eq_div_mul,hdiv,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
      apply ih
      · intro k hk;rw [hk];specialize h0 (c+1) rfl
        rw [hpow,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at h0;exact h0
      · intro j hj;specialize hlt (j+1) (by omega)
        have hpj:16^(j+1)=16*16^j:=by rw [Nat.pow_succ,Nat.mul_comm]
        rw [hpj,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at hlt;exact hlt
  intro ps c hbd hnd
  induction ps generalizing c with
  | nil=>simp
  | cons p tl ih =>
    simp only [List.foldl_cons,Nat.zero_add,List.map_cons,List.nodup_cons] at hnd ⊢
    rw [hfold]
    have hp:=hbd p List.mem_cons_self
    have htl:=fun q hq=>hbd q (List.mem_cons_of_mem p hq)
    have hterm:∀ k,(p.1*16^p.2 / 16^k)%16=if p.2=k then p.1 else 0:=by
      intro k
      by_cases he:p.2=k
      · subst he;simp only [↓reduceIte];rw [Nat.mul_div_cancel _ (Nat.pow_pos (by omega))];omega
      · simp only [he,↓reduceIte]
        by_cases hlt':p.2<k
        · have hk:16^k=16^p.2*16^(k - p.2):=by rw [←Nat.pow_add,Nat.add_sub_of_le (by omega)]
          have hge16:16<=16^(k - p.2):=by
            calc 16=16^1:=by decide
              _<=16^(k - p.2):=Nat.pow_le_pow_right (by omega) (by omega)
          have h0:p.1*16^p.2<16^k:=by
            rw [hk,Nat.mul_comm (16^p.2)]
            exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
          rw [Nat.div_eq_of_lt h0]
        · have hp2:16^p.2=16^k*16^(p.2 - k):=by rw [←Nat.pow_add,Nat.add_sub_of_le (by omega)]
          have hge16:16 ∣ 16^(p.2 - k):=by
            have:p.2 - k=(p.2 - k - 1)+1:=by omega
            rw [this,Nat.pow_succ];exact Nat.dvd_mul_left 16 _
          rw [hp2,← Nat.mul_assoc,Nat.mul_comm p.1,Nat.mul_assoc,Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
          rcases hge16 with ⟨m,hm⟩
          rw [hm,← Nat.mul_assoc,Nat.mul_comm p.1 16,Nat.mul_assoc,Nat.mul_mod_right]
    have hdisj:∀ k,((p.1*16^p.2 / 16^k)%16=0\/(tl.foldl (fun acc q=>acc+q.1*16^q.2) 0 / 16^k)%16=0):=by
      intro k
      by_cases he:p.2=k
      · right
        have hih:=ih k htl hnd.2
        have hnone:tl.find? (fun q=>q.2 == k)=none:=by
          rw [List.find?_eq_none]
          intro q hq;simp only [beq_iff_eq]
          intro heq;exact hnd.1 (List.mem_map.mpr ⟨q,hq,heq.trans he.symm⟩)
        rw [hnone] at hih;exact hih
      · left;rw [hterm k];simp only [he,↓reduceIte]
    have hlt_all:∀ j<c,(p.1*16^p.2 / 16^j)%16+(tl.foldl (fun acc q=>acc+q.1*16^q.2) 0 / 16^j)%16<16:=by
      intro j _
      rcases hdisj j with h1 | h2
      · rw [h1,Nat.zero_add];exact Nat.mod_lt _ (by omega)
      · rw [h2,Nat.add_zero];exact Nat.mod_lt _ (by omega)
    rw [hadd_mod _ _ c (fun k _=>hdisj k) hlt_all,hterm c,ih c htl hnd.2]
    simp only [List.find?_cons]
    by_cases he:p.2=c
    · have hnone:tl.find? (fun q=>q.2 == c)=none:=by
        rw [List.find?_eq_none];intro q hq;simp only [beq_iff_eq]
        intro heq;exact hnd.1 (List.mem_map.mpr ⟨q,hq,heq.trans he.symm⟩)
      rw [hnone,he];simp
    · simp only [he,↓reduceIte,Nat.zero_add];rw [beq_eq_false_iff_ne.mpr he]
private theorem land_shr_28 (w k:ℕ) :
    Nat.land (Nat.shiftRight w k) 28=Nat.shiftLeft ((w / 2^(k+2))%8) 2:=by
  apply Nat.eq_of_testBit_eq;intro i
  change ((w >>> k) &&& (7 <<< 2)).testBit i=((w / 2^(k+2)%2^3) <<< 2).testBit i
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases hi:2<=i
  · by_cases h3':i - 2<3
    · have h7':∀ j<3,(7:ℕ).testBit j=true:=by decide
      have heq:i - 2+(k+2)=k+i:=by omega
      simp [hi,h7' _ h3',h3',heq]
    · have hf1:(7:ℕ).testBit (i - 2)=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide:7<2^3) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi,hf1,h3']
  · simp [hi]
private theorem land_shl2_28 (w:ℕ) :
    Nat.land (Nat.shiftLeft w 2) 28=Nat.shiftLeft (w%8) 2:=by
  apply Nat.eq_of_testBit_eq;intro i
  change ((w <<< 2) &&& (7 <<< 2)).testBit i=((w%2^3) <<< 2).testBit i
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
  by_cases hi:2<=i
  · by_cases h3':i - 2<3
    · have h7':∀ j<3,(7:ℕ).testBit j=true:=by decide
      simp [hi,h7' _ h3',h3']
    · have hf1:(7:ℕ).testBit (i - 2)=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide:7<2^3) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi,hf1,h3']
  · simp [hi]
private theorem inv32Spec_pack8 {b0 b1 b2 b3 b4 b5 b6 b7:ℕ}
    (h0:b0<8) (h1:b1<8) (h2:b2<8) (h3:b3<8)
    (h4:b4<8) (h5:b5<8) (h6:b6<8) (h7:b7<8) :
    inv32Spec (pack8 b0 b1 b2 b3 b4 b5 b6 b7) =
      ([(1,b1),(2,b2),(3,b3),(4,b4),(5,b5),(6,b6),(7,b7)]:List (ℕ × ℕ)).foldl
        (fun acc p=>acc+p.1*16^p.2) 0:=by
  unfold inv32Spec
  rw [land_shr_28,land_shr_28,land_shr_28,land_shr_28,land_shr_28,land_shr_28,land_shl2_28]
  have hs1:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^18%8=b1:=by unfold pack8;omega
  have hs2:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^15%8=b2:=by unfold pack8;omega
  have hs3:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^12%8=b3:=by unfold pack8;omega
  have hs4:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^9%8=b4:=by unfold pack8;omega
  have hs5:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^6%8=b5:=by unfold pack8;omega
  have hs6:pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^3%8=b6:=by unfold pack8;omega
  have hs7:pack8 b0 b1 b2 b3 b4 b5 b6 b7%8=b7:=by unfold pack8;omega
  rw [hs1,hs2,hs3,hs4,hs5,hs6,hs7]
  simp only [shiftLeft_eq_mul,List.foldl_cons,List.foldl_nil,Nat.zero_add,Nat.add_eq]
  have hp16:∀ k,2^(k*4)=16^k:=fun k=>by rw [Nat.mul_comm,Nat.pow_mul]
  simp only [show (2^2:ℕ)=4 by decide,hp16];omega
theorem inv32_nibble_relab {u:List ℕ} (hu:PermW 8 u) {a:ℕ} (ha:a∈u) :
    Nat.land (Nat.shiftRight (inv32 (enc8 u)) (Nat.shiftLeft (a - 1) 2)) 7=relab u a - 1:=by
  rw [inv32_eq_spec]
  rcases permW8_decomp hu with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,rfl,hnd,hsum_u⟩
  clear hsum_u
  rw [enc8_eight];simp only [Nat.add_sub_cancel]
  have hsh:Nat.shiftLeft (a - 1) 2=4*(a - 1):=by rw [shiftLeft_eq_mul];omega
  rw [hsh,show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one,shiftRight_eq_div,
      show 2^(4*(a - 1))=16^(a - 1) by rw [Nat.pow_mul],
      inv32Spec_pack8 h0 h1 h2 h3 h4 h5 h6 h7]
  have hnd1:([b1,b2,b3,b4,b5,b6,b7]:List ℕ).Nodup:=(List.nodup_cons.mp hnd).2
  have hex:=nibble_sum_extract [(1,b1),(2,b2),(3,b3),(4,b4),(5,b5),(6,b6),(7,b7)] (a - 1)
    (by intro p hp;simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl<;>omega)
    (by simpa using hnd1)
  have hmod8:∀ x,x%8=(x%16)%8:=fun x=>by omega
  change (_ / 16^(a - 1))%8=_
  rw [hmod8,hex]
  unfold relab
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hnd ha
  rcases hnd with ⟨⟨n01,n02,n03,n04,n05,n06,n07⟩,
    ⟨n12,n13,n14,n15,n16,n17⟩,⟨n23,n24,n25,n26,n27⟩,
    ⟨n34,n35,n36,n37⟩,⟨n45,n46,n47⟩,⟨n56,n57⟩,⟨n67,_⟩⟩
  have hbne:∀ x y:ℕ,x≠y->(x == y)=false:=fun _ _ h=>beq_eq_false_iff_ne.mpr h
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [hbne _ _ (Ne.symm n01),hbne _ _ (Ne.symm n02),hbne _ _ (Ne.symm n03),
      hbne _ _ (Ne.symm n04),hbne _ _ (Ne.symm n05),hbne _ _ (Ne.symm n06),hbne _ _ (Ne.symm n07)]
  · simp [n01]
  · simp [hbne _ _ n12,n02,n12]
  · simp [hbne _ _ n13,hbne _ _ n23,n03,n13,n23]
  · simp [hbne _ _ n14,hbne _ _ n24,hbne _ _ n34,n04,n14,n24,n34]
  · simp [hbne _ _ n15,hbne _ _ n25,hbne _ _ n35,hbne _ _ n45,n05,n15,n25,n35,n45]
  · simp [hbne _ _ n16,hbne _ _ n26,hbne _ _ n36,hbne _ _ n46,hbne _ _ n56,n06,n16,n26,n36,n46,n56]
  · simp [hbne _ _ n17,hbne _ _ n27,hbne _ _ n37,hbne _ _ n47,hbne _ _ n57,hbne _ _ n67,n07,n17,n27,n37,n47,n57,n67]
private theorem pack8_div_mod {b0 b1 b2 b3 b4 b5 b6 b7:ℕ}
    (h0:b0<8) (h1:b1<8) (h2:b2<8) (h3:b3<8)
    (h4:b4<8) (h5:b5<8) (h6:b6<8) (h7:b7<8) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^21%8=b0 ∧
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^18%8=b1 ∧
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^15%8=b2 ∧
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^12%8=b3 ∧
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^9%8=b4 ∧
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^6%8=b5 ∧
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^3%8=b6 ∧
    pack8 b0 b1 b2 b3 b4 b5 b6 b7%8=b7:=by
  unfold pack8;refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
private theorem pack7_div_mod {p0 p1 p2 p3 p4 p5 p6:ℕ}
    (h0:p0<8) (h1:p1<8) (h2:p2<8) (h3:p3<8)
    (h4:p4<8) (h5:p5<8) (h6:p6<8) :
    let t:=(((((p0*8+p1)*8+p2)*8+p3)*8+p4)*8+p5)*8+p6
    t / 2^18%2^3=p0/\t / 2^15%2^3=p1/\t / 2^12%2^3=p2 ∧
    t / 2^9%2^3=p3/\t / 2^6%2^3=p4/\t / 2^3%2^3=p5/\t%2^3=p6:=by
  dsimp only;refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
theorem restoreP7_compose21 {u v:List ℕ} (hu:PermW 8 u) (hv:PermW 8 v) :
    restoreP7 (compose21 (inv32 (enc8 u)) (enc8 v))=enc8 (v.map (relab u)):=by
  have hvr:=hu.map_relab hv
  rcases permW8_digits hv with ⟨c0,c1,c2,c3,c4,c5,c6,c7,hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7,hveq⟩
  subst hveq
  have hm:∀ c,c<8->c+1∈u:=fun c hc=>(hu.2.2 (c+1)).mpr (by omega)
  have hr:∀ c,c<8->relab u (c+1) - 1<8/\1 ≤ relab u (c+1):=fun c hc=>by
    have:=relab_range (hm c hc);rw [hu.2.1] at this;omega
  set p0:=relab u (c0+1) - 1;set p1:=relab u (c1+1) - 1
  set p2:=relab u (c2+1) - 1;set p3:=relab u (c3+1) - 1
  set p4:=relab u (c4+1) - 1;set p5:=relab u (c5+1) - 1
  set p6:=relab u (c6+1) - 1;set p7:=relab u (c7+1) - 1
  have h0:=(hr c0 hc0).1;have h1:=(hr c1 hc1).1;have h2:=(hr c2 hc2).1;have h3:=(hr c3 hc3).1
  have h4:=(hr c4 hc4).1;have h5:=(hr c5 hc5).1;have h6:=(hr c6 hc6).1;have h7:=(hr c7 hc7).1
  have hsum:p0+p1+p2+p3+p4+p5+p6+p7=28:=by
    rcases permW8_decomp hvr with ⟨d0,d1,d2,d3,d4,d5,d6,d7,_,_,_,_,_,_,_,_,heq,_,hs⟩
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at heq
    have:=(hr c0 hc0).2;have:=(hr c1 hc1).2;have:=(hr c2 hc2).2;have:=(hr c3 hc3).2
    have:=(hr c4 hc4).2;have:=(hr c5 hc5).2;have:=(hr c6 hc6).2;have:=(hr c7 hc7).2
    omega
  have hc21:compose21 (inv32 (enc8 u)) (enc8 [c0+1,c1+1,c2+1,c3+1,c4+1,c5+1,c6+1,c7+1]) =
      ((((((p0*8+p1)*8+p2)*8+p3)*8+p4)*8+p5)*8+p6):=by
    unfold compose21
    simp only [enc8_eight,Nat.add_sub_cancel,land_shr_28]
    have hdm:=pack8_div_mod hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7
    rw [show (19+2:ℕ)=21 by rfl,show (16+2:ℕ)=18 by rfl,show (13+2:ℕ)=15 by rfl,
        show (10+2:ℕ)=12 by rfl,show (7+2:ℕ)=9 by rfl,show (4+2:ℕ)=6 by rfl,
        show (1+2:ℕ)=3 by rfl]
    rw [hdm.1,hdm.2.1,hdm.2.2.1,hdm.2.2.2.1,hdm.2.2.2.2.1,hdm.2.2.2.2.2.1,hdm.2.2.2.2.2.2.1]
    have hn:=fun c (hc:c<8)=>inv32_nibble_relab hu (hm c hc)
    simp only [Nat.add_sub_cancel] at hn
    rw [hn c0 hc0,hn c1 hc1,hn c2 hc2,hn c3 hc3,hn c4 hc4,hn c5 hc5,hn c6 hc6]
    simp only [shiftLeft_eq_mul,Nat.add_eq]
    clear hdm hn hsum;omega
  rw [hc21]
  unfold restoreP7
  simp only [List.map_cons,List.map_nil,enc8_eight,pack8,
    show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one,shiftRight_eq_div]
  change Nat.lor (Nat.shiftLeft _ 3) (Nat.sub 28 _)=_
  have hdm7:=pack7_div_mod h0 h1 h2 h3 h4 h5 h6
  rw [hdm7.1,hdm7.2.1,hdm7.2.2.1,hdm7.2.2.2.1,hdm7.2.2.2.2.1,hdm7.2.2.2.2.2.1,hdm7.2.2.2.2.2.2]
  clear hdm7 hc21
  have hp7:Nat.sub 28 (Nat.add p0 (Nat.add p1 (Nat.add p2 (Nat.add p3 (Nat.add p4 (Nat.add p5 p6))))))=p7:=by
    simp only [Nat.add_eq,Nat.sub_eq];omega
  rw [hp7,lor_shiftLeft_eq_add (k:=3) h7]
  rfl
theorem compose21_ne_zero {u v:List ℕ} (hu:PermW 8 u) (hv:PermW 8 v) :
    compose21 (inv32 (enc8 u)) (enc8 v)≠0:=by
  intro hz
  have h:=restoreP7_compose21 hu hv
  rw [hz] at h
  have hvr:=hu.map_relab hv
  rcases permW8_decomp hvr with ⟨d0,d1,d2,d3,d4,d5,d6,d7,h0,h1,h2,h3,h4,h5,h6,h7,heq,_,hsum⟩
  rw [heq] at h
  simp only [restoreP7,enc8_eight,pack8,Nat.add_sub_cancel] at h
  change 28=_ at h
  have hd:d0=0/\d1=0/\d2=0/\d3=0/\d4=0/\d5=0:=by clear hsum;omega
  omega
theorem map_seam8W (f:ℕ->ℕ) (y:List ℕ) (hy:y.length=8) (ek:ℕ) :
    (seam8W y ek).map f=seam8W (y.map f) ek:=by
  match y with
  | [a,b,c,d,e,g,h,i] =>
    unfold seam8W;match ek with | 0 | 1 | 2 | 3 | 4 | _+5=>rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_]
  | [_,_,_,_,_,_] | [_,_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_ =>
    simp at hy
theorem permW_seam5W {y:List ℕ} (hy:PermW 8 y):PermW 8 (seam5W y):=
  permW_seam8W hy 5
theorem map_seam5W (f:ℕ->ℕ) (y:List ℕ) (hy:y.length=8) :
    (seam5W y).map f=seam5W (y.map f):=
  map_seam8W f y hy 5
theorem map_pieceBlkW (f:ℕ->ℕ) (p:List ℕ) (hp:p.length=8) :
    ∀ s<7,(pieceBlkW p s).map f=pieceBlkW (p.map f) s:=by
  match p with
  | [a,b,c,d,e,g,h,i] =>
    have hev1:=pieceBlkW_eval a b c d e g h i
    have hev2:=pieceBlkW_eval (f a) (f b) (f c) (f d) (f e) (f g) (f h) (f i)
    intro s hs
    simp only [List.map_cons,List.map_nil]
    match s with
    | 0=>rw [hev1.1,hev2.1];rfl
    | 1=>rw [hev1.2.1,hev2.2.1];rfl
    | 2=>rw [hev1.2.2.1,hev2.2.2.1];rfl
    | 3=>rw [hev1.2.2.2.1,hev2.2.2.2.1];rfl
    | 4=>rw [hev1.2.2.2.2.1,hev2.2.2.2.2.1];rfl
    | 5=>rw [hev1.2.2.2.2.2.1,hev2.2.2.2.2.2.1];rfl
    | 6=>rw [hev1.2.2.2.2.2.2,hev2.2.2.2.2.2.2];rfl
    | _+7=>omega
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_]
  | [_,_,_,_,_,_] | [_,_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_ =>
    simp at hp
theorem map_stepZ1W (f:ℕ->ℕ) (y:List ℕ) (hy:y.length=8) :
    (stepZ1W y).map f=stepZ1W (y.map f):=by
  match y with
  | [a,b,c,d,e,g,h,i] =>
    simp only [List.map_cons,List.map_nil,stepZ1W_eight]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_]
  | [_,_,_,_,_,_] | [_,_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_ =>
    simp at hy
theorem map_stepZPowW (f:ℕ->ℕ) :
    ∀ k (y:List ℕ),y.length=8->(stepZPowW k y).map f=stepZPowW k (y.map f)
  | 0,_,_=>rfl
  | k+1,y,hy=>by
    have hlen1:(stepZ1W y).length=8:=by
      match y with
      | [a,b,c,d,e,g,h,i]=>rw [stepZ1W_eight];rfl
      | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_]
      | [_,_,_,_,_,_] | [_,_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_=>simp at hy
    simp only [stepZPowW]
    rw [map_stepZPowW f k (stepZ1W y) hlen1,map_stepZ1W f y hy]
def EntValid (e:ℕ) (U:List (List ℕ)):Prop:=
  ∃ u0:List ℕ,PermW 8 u0/\inv32 (enc8 u0)=Nat.shiftRight e 32 ∧
    ∀ h hb,h ≤ 5->hb<7->h*8+hb<Nat.land (Nat.shiftRight e 24) 63 →
      ∃ w∈U,enc8 (w.map (relab u0))=blkOf (seam5 (stepZPow h pId24)) hb
def HistValid (hist:ℕ) (U:List (List ℕ)):Prop:=
  ∀ md,getSlot hist md≠0->EntValid (getSlot hist md) U
theorem histValid_zero (U:List (List ℕ)):HistValid 0 U:=by
  intro md h;simp [getSlot] at h
theorem entValid_mono {e:ℕ} {U1 U2:List (List ℕ)} (he:EntValid e U1) (hsub:∀ w∈U1,w∈U2) :
    EntValid e U2:=by
  rcases he with ⟨u0,hu0,hinv,hblks⟩
  exact ⟨u0,hu0,hinv,fun h hb hh hhb hlt =>
    let ⟨w,hw,hwEq⟩:=hblks h hb hh hhb hlt;⟨w,hsub w hw,hwEq⟩⟩
theorem histValid_mono {hist:ℕ} {U1 U2:List (List ℕ)} (h:HistValid hist U1) (hsub:∀ w∈U1,w∈U2) :
    HistValid hist U2:=fun md hne=>entValid_mono (h md hne) hsub
theorem getSlot_pushHist {ent hist:ℕ} (hent:ent<2^64) (md:ℕ) :
    getSlot (pushHist ent hist) md=if md=0 then ent else getSlot hist (md - 1):=by
  unfold getSlot pushHist
  rw [lor_shiftLeft_eq_add hent,show (0xffffffffffffffff:ℕ)=2^64 - 1 by decide,
      land_pow_sub_one,shiftRight_eq_div]
  cases md with
  | zero =>
    rw [shiftLeft_eq_mul,Nat.zero_mul,Nat.pow_zero,Nat.div_one]
    simp only [↓reduceIte]
    have:(hist*2^64+ent)%2^64=ent%2^64:=by rw [Nat.mul_comm hist,Nat.mul_add_mod]
    rw [this,Nat.mod_eq_of_lt hent]
  | succ m =>
    simp only [Nat.add_sub_cancel,Nat.succ_ne_zero,↓reduceIte]
    rw [show Nat.shiftLeft (m+1) 6=64+Nat.shiftLeft m 6 by rw [shiftLeft_eq_mul,shiftLeft_eq_mul];omega,
        Nat.pow_add,← Nat.div_div_eq_div_mul,
        show (hist*2^64+ent) / 2^64=hist by rw [Nat.mul_comm hist,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hent,Nat.add_zero],
        land_pow_sub_one,shiftRight_eq_div]
theorem histValid_pushHist {ent hist:ℕ} {U:List (List ℕ)}
    (hent_lt:ent<2^64) (he:EntValid ent U) (hh:HistValid hist U) :
    HistValid (pushHist ent hist) U:=by
  intro md hne
  rw [getSlot_pushHist hent_lt] at hne ⊢
  by_cases hmd:md=0
  · simp only [hmd,↓reduceIte];exact he
  · simp only [hmd,↓reduceIte] at hne ⊢;exact hh (md - 1) hne
theorem getSlot_appendHist {curLen curHist hist:ℕ} (hcl:curHist<2^(curLen*64)) (md:ℕ) :
    getSlot (appendHist curLen curHist hist) md =
      if md<curLen then getSlot curHist md else getSlot hist (md - curLen):=by
  unfold getSlot appendHist
  have hsh6:∀ x,Nat.shiftLeft x 6=x*64:=fun x=>by rw [shiftLeft_eq_mul];omega
  rw [hsh6 curLen,lor_shiftLeft_eq_add hcl,show (0xffffffffffffffff:ℕ)=2^64 - 1 by decide,
      land_pow_sub_one,shiftRight_eq_div]
  by_cases hlt:md<curLen
  · simp only [hlt,↓reduceIte]
    rw [hsh6 md]
    have hpow:2^(curLen*64)=2^(md*64)*(2^64*2^((curLen - md - 1)*64)):=by
      rw [←Nat.pow_add,← Nat.pow_add];congr 1;omega
    have hdiv:(hist*2^(curLen*64)+curHist) / 2^(md*64) =
        2^64*(2^((curLen - md - 1)*64)*hist)+curHist / 2^(md*64):=by
      have hmul:hist*2^(curLen*64)=2^(md*64)*(2^64*(2^((curLen - md - 1)*64)*hist)):=by
        rw [hpow];ring
      rw [hmul,Nat.mul_add_div (Nat.pow_pos (by omega))]
    rw [hdiv,Nat.mul_add_mod,land_pow_sub_one,shiftRight_eq_div]
  · simp only [hlt,↓reduceIte]
    rw [show Nat.shiftLeft md 6=curLen*64+(md - curLen)*64 by rw [hsh6 md];omega,
        Nat.pow_add,← Nat.div_div_eq_div_mul,
        show (hist*2^(curLen*64)+curHist) / 2^(curLen*64)=hist by
          rw [Nat.mul_comm hist,Nat.mul_add_div (Nat.pow_pos (by omega)),Nat.div_eq_of_lt hcl,Nat.add_zero],
        land_pow_sub_one,shiftRight_eq_div,hsh6 (md - curLen)]
theorem histValid_appendHist {curLen curHist hist:ℕ} {U:List (List ℕ)}
    (hcl:curHist<2^(curLen*64)) (hc:HistValid curHist U) (hh:HistValid hist U) :
    HistValid (appendHist curLen curHist hist) U:=by
  intro md hne
  rw [getSlot_appendHist hcl] at hne ⊢
  by_cases hlt:md<curLen
  · simp only [hlt,↓reduceIte] at hne ⊢;exact hc md hne
  · simp only [hlt,↓reduceIte] at hne ⊢;exact hh (md - curLen) hne
theorem getSlowSlot_valid {curLen curHist hist md:ℕ} {U:List (List ℕ)}
    (hc:HistValid curHist U) (hh:HistValid hist U)
    (hne:getSlowSlot curLen curHist hist md≠0) :
    EntValid (getSlowSlot curLen curHist hist md) U:=by
  unfold getSlowSlot at hne ⊢;rw [N8Line1Local.cond_rec] at hne ⊢
  cases hb:Nat.blt md curLen with
  | true=>rw [hb] at hne;exact hc md hne
  | false=>rw [hb] at hne;exact hh (Nat.sub md curLen) hne
private theorem inv32_lt_2_32 {u:List ℕ} (hu:PermW 8 u):inv32 (enc8 u)<2^32:=by
  rw [inv32_eq_spec]
  rcases permW8_decomp hu with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0',h1',h2',h3',h4',h5',h6',h7',rfl,hnd,hsum_u⟩
  clear hsum_u
  rw [enc8_eight];simp only [Nat.add_sub_cancel]
  rw [inv32Spec_pack8 h0' h1' h2' h3' h4' h5' h6' h7']
  have hbound:∀ (ps:List (ℕ × ℕ)),(∀ p∈ps,p.1<8/\p.2<8)->(ps.map Prod.snd).Nodup →
      ps.foldl (fun acc p=>acc+p.1*16^p.2) 0<2^32:=by
    intro ps hbd hnd'
    have hfold:∀ (acc:ℕ) (l:List (ℕ × ℕ)),
        l.foldl (fun a p=>a+p.1*16^p.2) acc=acc+l.foldl (fun a p=>a+p.1*16^p.2) 0:=by
      intro acc l;induction l generalizing acc with
      | nil=>simp
      | cons p tl ih=>simp only [List.foldl_cons,Nat.zero_add];rw [ih,ih (p.1*16^p.2)];omega
    have hle_sum:∀ (l:List (ℕ × ℕ)),(∀ p∈l,p.1<8/\p.2<8)->(l.map Prod.snd).Nodup →
        l.foldl (fun a p=>a+p.1*16^p.2) 0<=7*(l.map (fun p=>16^p.2)).sum:=by
      intro l;induction l with
      | nil=>intro _ _;simp
      | cons p tl ih =>
        intro hb hn;simp only [List.foldl_cons,Nat.zero_add,List.map_cons,List.sum_cons]
        rw [hfold]
        have hp:=hb p List.mem_cons_self
        have htl:=ih (fun q hq=>hb q (List.mem_cons_of_mem p hq)) (List.nodup_cons.mp hn).2
        have:p.1*16^p.2<=7*16^p.2:=Nat.mul_le_mul_right _ (by omega)
        omega
    have hsub_sum:∀ (l:List ℕ),(∀ x∈l,x<8)->l.Nodup →
        (l.map (fun x=>16^x)).sum<=([0,1,2,3,4,5,6,7].map (fun x=>16^x)).sum:=by
      intro l hl hnl
      have hsub':l ⊆ [0,1,2,3,4,5,6,7]:=by
        intro x hx;have:=hl x hx;simp only [List.mem_cons,List.not_mem_nil,or_false];omega
      have:∀ (a b:List ℕ),a.Nodup->b.Nodup->a ⊆ b->(a.map (fun x=>16^x)).sum ≤ (b.map (fun x=>16^x)).sum:=by
        intro a;induction a with
        | nil=>intro _ _ _ _;simp
        | cons x xs iha =>
          intro b hna hnb hs
          have hx:x∈b:=hs List.mem_cons_self
          have hpb:=List.perm_cons_erase hx
          have hnb':=(hpb.nodup_iff.mp hnb)
          have hs':xs ⊆ b.erase x:=by
            intro y hy
            have hyb:y∈b:=hs (List.mem_cons_of_mem x hy)
            have hne:y≠x:=fun he=>(List.nodup_cons.mp hna).1 (he▸hy)
            exact (List.mem_erase_of_ne hne).mpr hyb
          have hle':=iha (b.erase x) (List.nodup_cons.mp hna).2 (List.nodup_cons.mp hnb').2 hs'
          have heq:=(hpb.map (fun z=>16^z)).sum_eq
          simp only [List.map_cons,List.sum_cons] at heq ⊢;omega
      exact this l [0,1,2,3,4,5,6,7] hnl (by decide) hsub'
    have h1':=hle_sum ps hbd hnd'
    have h2':=hsub_sum (ps.map Prod.snd) (fun x hx=>by rcases List.mem_map.mp hx with ⟨p,hp,rfl⟩;exact (hbd p hp).2) hnd'
    rw [List.map_map] at h2'
    have h3':7*(([0,1,2,3,4,5,6,7]:List ℕ).map (fun x=>16^x)).sum<2^32:=by decide
    have h4':ps.map (fun p=>16^p.2)=ps.map ((fun x=>16^x) ∘ Prod.snd):=rfl
    rw [h4'] at h1';omega
  exact hbound _ (by intro p hp;simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
                     rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl<;>omega)
    (by simpa using (List.nodup_cons.mp hnd).2)
theorem packMacroEnt_lt {y0:List ℕ} (hy0:PermW 8 y0) {zLim limLast:ℕ}
    (hz:zLim<=5) (hl:limLast<=7) :
    packMacroEnt (enc8 y0) zLim limLast (inv32 (enc8 y0))<2^64:=by
  unfold packMacroEnt
  have hylt:=enc8_lt_of_permW hy0
  have hilt:=inv32_lt_2_32 hy0
  rw [lor_shiftLeft_eq_add (k:=24) hylt,lor_shiftLeft_eq_add (k:=27) (by omega),
      lor_shiftLeft_eq_add (k:=32) (by omega)]
  omega
theorem packSlowEnt_lt {p:List ℕ} (hp:PermW 8 p) {lim:ℕ} (hl:lim<=7) :
    packSlowEnt (enc8 p) lim (inv32 (unseam5 (enc8 p)))<2^64:=by
  unfold packSlowEnt
  have hplt:=enc8_lt_of_permW hp
  have hilt:inv32 (unseam5 (enc8 p))<2^32:=by rw [unseam5_enc8 hp];exact inv32_lt_2_32 (permW_unseam5W hp)
  rw [lor_shiftLeft_eq_add (k:=24) hplt,show (0x40000000:ℕ)=Nat.shiftLeft 1 30 by decide,
      lor_shiftLeft_eq_add (k:=30) (by omega),lor_shiftLeft_eq_add (k:=32) (by omega)]
  omega
private theorem permW8_range:PermW 8 (List.range' 1 8):=
  ⟨by decide,rfl,fun a=>by
    change a∈[1,2,3,4,5,6,7,8]<->1<=a/\a<=8
    simp only [List.mem_cons,List.not_mem_nil,or_false];omega⟩
theorem packMacroEnt_valid {y0:List ℕ} (hy0:PermW 8 y0) {zLim limLast:ℕ}
    (hz:zLim<=5) (hl:limLast<=7) {U:List (List ℕ)}
    (hblks:∀ h hb,h ≤ zLim->hb<(if h<zLim then 7 else limLast) →
      pieceBlkW (seam5W (stepZPowW h y0)) hb∈U) :
    EntValid (packMacroEnt (enc8 y0) zLim limLast (inv32 (enc8 y0))) U:=by
  refine ⟨y0,hy0,?_,?_⟩
  · unfold packMacroEnt
    have hylt:=enc8_lt_of_permW hy0
    rw [lor_shiftLeft_eq_add (k:=24) hylt,lor_shiftLeft_eq_add (k:=27) (by omega),
        lor_shiftLeft_eq_add (k:=32) (by omega),shiftRight_eq_div];omega
  · intro h hb hh hhb hlt
    unfold packMacroEnt at hlt
    have hylt:=enc8_lt_of_permW hy0
    rw [lor_shiftLeft_eq_add (k:=24) hylt,lor_shiftLeft_eq_add (k:=27) (by omega),
        lor_shiftLeft_eq_add (k:=32) (by omega),shiftRight_eq_div,
        show (63:ℕ)=2^6 - 1 by decide,land_pow_sub_one] at hlt
    have hlim:h*8+hb<zLim*8+limLast:=by omega
    have hhle:h<=zLim:=by omega
    have hblt:hb<(if h<zLim then 7 else limLast):=by split<;>omega
    refine ⟨pieceBlkW (seam5W (stepZPowW h y0)) hb,hblks h hb hhle hblt,?_⟩
    have hzp:=permW_stepZPowW hy0 h
    have hzr:=permW_stepZPowW permW8_range h
    rw [map_pieceBlkW _ _ (permW_seam5W hzp).2.1 hb hhb,
        map_seam5W _ _ hzp.2.1,
        map_stepZPowW _ h y0 hy0.2.1,
        map_relab_self hy0.1,hy0.2.1,
        ← blkOf_enc8 (permW_seam5W hzr) hhb,
        ← seam5_enc8 hzr,
        ← stepZPow_enc8 permW8_range h]
    rfl
theorem packSlowEnt_valid {p:List ℕ} (hp:PermW 8 p) {lim:ℕ} (hl:lim<=7)
    {U:List (List ℕ)} (hblks:∀ hb<lim,pieceBlkW p hb∈U) :
    EntValid (packSlowEnt (enc8 p) lim (inv32 (unseam5 (enc8 p)))) U:=by
  have hpu:=permW_unseam5W hp
  refine ⟨unseam5W p,hpu,?_,?_⟩
  · unfold packSlowEnt
    have hplt:=enc8_lt_of_permW hp
    rw [lor_shiftLeft_eq_add (k:=24) hplt,show (0x40000000:ℕ)=Nat.shiftLeft 1 30 by decide,
        lor_shiftLeft_eq_add (k:=30) (by omega),lor_shiftLeft_eq_add (k:=32) (by omega),
        shiftRight_eq_div,unseam5_enc8 hp];omega
  · intro h hb hh hhb hlt
    unfold packSlowEnt at hlt
    have hplt:=enc8_lt_of_permW hp
    rw [lor_shiftLeft_eq_add (k:=24) hplt,show (0x40000000:ℕ)=Nat.shiftLeft 1 30 by decide,
        lor_shiftLeft_eq_add (k:=30) (by omega),lor_shiftLeft_eq_add (k:=32) (by omega),
        shiftRight_eq_div,show (63:ℕ)=2^6 - 1 by decide,land_pow_sub_one] at hlt
    have hh0:h=0:=by omega
    have hblt:hb<lim:=by omega
    subst hh0
    refine ⟨pieceBlkW p hb,hblks hb hblt,?_⟩
    rw [map_pieceBlkW _ _ hp.2.1 hb hhb]
    have hmp:p.map (relab (unseam5W p))=seam5W (List.range' 1 8):=by
      rw [←hpu.2.1,← map_relab_self hpu.1,← map_seam5W _ _ hpu.2.1,seam5W_unseam5W hp]
    rw [hmp,← blkOf_enc8 (permW_seam5W permW8_range) hhb,← seam5_enc8 permW8_range]
    rfl
theorem entCollFast_anc_ne_zero {anc yB km:ℕ} (h:EntCollFast anc yB km):anc≠0:=by
  intro hz;subst hz;have:=h.1;simp at this
theorem entCollSlow_anc_ne_zero {anc yB s:ℕ} (h:EntCollSlow anc yB s):anc≠0:=by
  intro hz;subst hz;have:=h.1;simp at this
theorem entCollFast_contra {anc:ℕ} {y:List ℕ} {km:ℕ} {U:List (List ℕ)}
    (hy:PermW 8 y) (hanc:EntValid anc U) (hU:∀ w∈U,PermW 8 w)
    (hcoll:EntCollFast anc (enc8 y) km)
    {z_act d_act:ℕ} (hz1:1<=z_act) (hz4:z_act<=4) (hd:d_act=2\/d_act=3)
    (hkill:Nat.land km (Nat.shiftLeft 1 (if d_act=2 then z_act - 1 else z_act+3))=0)
    (hdisj:∀ z ≤ z_act,∀ s<(if z<z_act then 7 else 7 - d_act),
      ∀ w∈U,¬ w ~r pieceBlkW (seam5W (stepZPowW z y)) s):False:=by
  rcases hanc with ⟨u0,hu0,hinv,hblks⟩
  unfold EntCollFast at hcoll
  rcases hcoll with ⟨_,hcoll⟩
  rw [←hinv] at hcoll
  rcases hcoll with hc0 | ⟨h,hb,z,s,hh,hhb,hlim,hz,hs,hkm,hrot⟩
  · exact compose21_ne_zero hu0 hy hc0
  · -- Show z<=z_act and s<(if z<z_act then 7 else 7 - d_act) from hkill!
    have hzs:z<=z_act/\s<(if z<z_act then 7 else 7 - d_act):=by
      rw [←hkm] at hkill
      unfold keepMask8Of at hkill
      rw [N8Line1Local.cond_rec,N8Line1Local.cond_rec] at hkill
      set l2:=bif Nat.ble 5 s then z else Nat.sub z 1
      set l3:=bif Nat.ble 4 s then z else Nat.sub z 1
      have hl2_le:l2<=4:=by
        dsimp only [l2];cases Nat.ble 5 s<;>simp only [Bool.cond_true,Bool.cond_false,Nat.sub_eq]<;>omega
      have hl3_le:l3<=4:=by
        dsimp only [l3];cases Nat.ble 4 s<;>simp only [Bool.cond_true,Bool.cond_false,Nat.sub_eq]<;>omega
      have hmask_tb:∀ k<8,(Nat.lor (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 l3) 1) 4)
          (Nat.sub (Nat.shiftLeft 1 l2) 1)).testBit k =
          if k<4 then decide (k<l2) else decide (k - 4<l3):=by
        intro k hk
        change ((((Nat.shiftLeft 1 l3).sub 1) <<< 4) ||| (Nat.sub (Nat.shiftLeft 1 l2) 1)).testBit k=_
        rw [Nat.testBit_or,Nat.testBit_shiftLeft]
        have hpow_tb:∀ m j,(2^m - 1).testBit j=decide (j<m):=fun m j=>Nat.testBit_two_pow_sub_one m j
        have h1:Nat.sub (Nat.shiftLeft 1 l2) 1=2^l2 - 1:=by rw [shiftLeft_eq_mul,Nat.one_mul];rfl
        have h2:Nat.sub (Nat.shiftLeft 1 l3) 1=2^l3 - 1:=by rw [shiftLeft_eq_mul,Nat.one_mul];rfl
        rw [h1,h2,hpow_tb,hpow_tb]
        by_cases hk4:k<4
        · have:¬ 4<=k:=by omega
          simp [hk4,this]
        · have hge:4<=k:=by omega
          have hlt2:¬ k<l2:=by omega
          simp [hk4,hge,hlt2]
      set bit:=if d_act=2 then z_act - 1 else z_act+3
      have hbit_lt:bit<8:=by dsimp only [bit];split<;>omega
      have htb0:=congrArg (fun n=>n.testBit bit) hkill
      rw [Nat.zero_testBit] at htb0
      change (_ &&& (1 <<< bit)).testBit bit=false at htb0
      rw [Nat.testBit_and,Nat.testBit_shiftLeft] at htb0
      simp only [Nat.le_refl,decide_true,Nat.sub_self,Bool.true_and] at htb0
      change (_&&true)=false at htb0
      rw [Bool.and_true,hmask_tb bit hbit_lt] at htb0
      rcases hd with rfl | rfl
      · have hbit_eq:bit=z_act - 1:=by simp [bit]
        rw [hbit_eq] at htb0;simp only [show z_act - 1<4 by omega,↓reduceIte] at htb0
        have hnot:¬ (z_act - 1<l2):=by
          intro hlt;rw [decide_eq_true hlt] at htb0;cases htb0
        by_cases hs5:5<=s
        · have:l2=z:=by dsimp only [l2];rw [Nat.ble_eq.mpr hs5];rfl
          rw [this] at hnot
          refine ⟨by omega,?_⟩
          simp only [show z<z_act by omega,↓reduceIte];exact hs
        · have:l2=z - 1:=by
            dsimp only [l2]
            have hf:Nat.ble 5 s=false:=by cases h:Nat.ble 5 s with | false=>rfl | true=>exfalso;exact hs5 (Nat.le_of_ble_eq_true h)
            rw [hf];rfl
          rw [this] at hnot
          refine ⟨by omega,?_⟩
          split<;>omega
      · have hbit_eq:bit=z_act+3:=by simp [bit]
        rw [hbit_eq] at htb0;simp only [show ¬ z_act+3<4 by omega,↓reduceIte] at htb0
        have hnot:¬ (z_act+3 - 4<l3):=by
          intro hlt;rw [decide_eq_true hlt] at htb0;cases htb0
        by_cases hs4:4<=s
        · have:l3=z:=by dsimp only [l3];rw [Nat.ble_eq.mpr hs4];rfl
          rw [this] at hnot
          refine ⟨by omega,?_⟩
          simp only [show z<z_act by omega,↓reduceIte];exact hs
        · have:l3=z - 1:=by
            dsimp only [l3]
            have hf:Nat.ble 4 s=false:=by cases h:Nat.ble 4 s with | false=>rfl | true=>exfalso;exact hs4 (Nat.le_of_ble_eq_true h)
            rw [hf];rfl
          rw [this] at hnot
          refine ⟨by omega,?_⟩
          split<;>omega
    rcases hblks h hb hh hhb hlim with ⟨w,hwU,hwEnc⟩
    have hrel:restoreP7 (compose21 (inv32 (enc8 u0)) (enc8 y))=enc8 (y.map (relab u0)):=
      restoreP7_compose21 hu0 hy
    rw [hrel] at hrot
    have hyr:=hu0.map_relab hy
    have hright:blkOf (seam5 (stepZPow z (enc8 (y.map (relab u0))))) s =
        enc8 ((pieceBlkW (seam5W (stepZPowW z y)) s).map (relab u0)):=by
      rw [stepZPow_enc8 hyr z,seam5_enc8 (permW_stepZPowW hyr z),
          blkOf_enc8 (permW_seam5W (permW_stepZPowW hyr z)) hs,
          map_pieceBlkW _ _ (permW_seam5W (permW_stepZPowW hy z)).2.1 s hs,
          map_seam5W _ _ (permW_stepZPowW hy z).2.1,map_stepZPowW _ z y hy.2.1]
    rw [←hwEnc,hright] at hrot
    have hwP:=hU w hwU
    have hw'P:=permW_pieceBlkW (permW_seam8W (permW_stepZPowW hy z) 5) hs
    have hrotR:=(rot7_enc8_eq_iff (hu0.map_relab hwP) (hu0.map_relab hw'P)).mp hrot
    exact hdisj z hzs.1 s hzs.2 w hwU (by
      by_contra hnr;exact not_isRotated_map_relab hu0 hwP hw'P hnr hrotR)
theorem entCollSlow_contra {anc:ℕ} {p:List ℕ} {sCol:ℕ} {U:List (List ℕ)}
    (hp:PermW 8 p) (hanc:EntValid anc U) (hU:∀ w∈U,PermW 8 w)
    (hcoll:EntCollSlow anc (unseam5 (enc8 p)) sCol)
    {d:ℕ} (hd:d<=6) (hkill:sCol<7 - d)
    (hdisj:∀ s<7 - d,∀ w∈U,¬ w ~r pieceBlkW p s):False:=by
  rcases hanc with ⟨u0,hu0,hinv,hblks⟩
  unfold EntCollSlow at hcoll
  rcases hcoll with ⟨_,hcoll⟩
  rw [←hinv,unseam5_enc8 hp] at hcoll
  have hpu:=permW_unseam5W hp
  rcases hcoll with hc0 | ⟨h,hb,hh,hhb,hlim,hs,hrot⟩
  · exact compose21_ne_zero hu0 hpu hc0
  · rcases hblks h hb hh hhb hlim with ⟨w,hwU,hwEnc⟩
    have hrel:restoreP7 (compose21 (inv32 (enc8 u0)) (enc8 (unseam5W p)))=enc8 ((unseam5W p).map (relab u0)):=
      restoreP7_compose21 hu0 hpu
    rw [hrel] at hrot
    have hpur:=hu0.map_relab hpu
    have hright:blkOf (seam5 (enc8 ((unseam5W p).map (relab u0)))) sCol =
        enc8 ((pieceBlkW p sCol).map (relab u0)):=by
      rw [seam5_enc8 hpur,blkOf_enc8 (permW_seam5W hpur) hs,
          ← map_seam5W _ _ hpu.2.1,seam5W_unseam5W hp,map_pieceBlkW _ _ hp.2.1 sCol hs]
    rw [←hwEnc,hright] at hrot
    have hwP:=hU w hwU
    have hw'P:=permW_pieceBlkW hp hs
    have hrotR:=(rot7_enc8_eq_iff (hu0.map_relab hwP) (hu0.map_relab hw'P)).mp hrot
    exact hdisj sCol hkill w hwU (by
      by_contra hnr;exact not_isRotated_map_relab hu0 hwP hw'P hnr hrotR)
end Superperm.SmallN.N8Line1Enc
