import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Defs
import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.MissingLengthAdditivity
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Basic

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Local.NewPlaces

open Bundle IndexRelabelling Move

variable {Λ : DepthSpace} {G : Ground Λ} {h k : ℕ ↪ ℕ} {B B' S X X' : G.Sub}

theorem odd_ne_even (m n : ℕ) : odd m ≠ even n := (even_ne_odd n m).symm

@[simp] theorem natEmbedding_refl_trans (f : ℕ ↪ ℕ) : (Function.Embedding.refl ℕ).trans f = f := rfl

@[simp] theorem natEmbedding_trans_refl (f : ℕ ↪ ℕ) : f.trans (.refl ℕ) = f := rfl

theorem both_apply (f g : ℕ ↪ ℕ) (n : ℕ) : both f g n = if n % 2 = 0 then 2 * f (n / 2) else 2 * g (n / 2) + 1 := rfl

@[simp] theorem both_left (f g) (S : G.Sub) : (G.rename (both f g)).sub (G.tensor.left S) = G.tensor.left ((G.rename f).sub S) := by
  simp only [G.left_eq, G.rename_rename_sub, even_trans_both]

@[simp] theorem both_right (f g) (S : G.Sub) : (G.rename (both f g)).sub (G.tensor.right S) = G.tensor.right ((G.rename g).sub S) := by
  simp only [G.right_eq, G.rename_rename_sub, odd_trans_both]

variable (G) in
abbrev hide (h : ℕ ↪ ℕ) : Embedding G.toBundle G.toBundle := G.rename (both (.refl ℕ) h)

variable (G) in
def spare (ne : ∀ m n, h m ≠ k n) : Tensor G.toBundle G.toBundle G.toBundle :=
  G.tensorOn (both (.refl ℕ) h) (k.trans odd) fun m n => by
    have := ne (m / 2) n
    simp only [both_apply, Function.Embedding.trans_apply, odd_apply]
    split_ifs <;> omega

theorem spare_left (ne : ∀ m n, h m ≠ k n) (X : G.Sub) : (spare G ne).left X = (hide G h).sub X := G.tensorOn_left ..

theorem spare_right (ne : ∀ m n, h m ≠ k n) (B : G.Sub) : (spare G ne).right B = G.tensor.right ((G.rename k).sub B) := by
  rw [spare, G.tensorOn_right, G.right_eq, G.rename_rename_sub]

abbrev widen (h k : ℕ ↪ ℕ) (X B : G.Sub) : G.Sub := (hide G h).sub X ⊔ G.tensor.right ((G.rename k).sub B)

theorem hide_widen (j h k) (X B : G.Sub) : (hide G j).sub (widen h k X B) = widen (h.trans j) (k.trans j) X B := by
  simp [G.rename_rename_sub, both_trans]

theorem missing_widen (ne : ∀ m n, h m ≠ k n) (X X' B : G.Sub) (hX : X.FinDeg := by finite_degree)
    (hX' : X'.FinDeg := by finite_degree) (hB : B.FinDeg := by finite_degree) :
    missing (widen h k X B) (widen h k X' B) = (1 - val B) * missing X X' := by
  simpa only [spare_left, spare_right, G.dim_eq] using missing_sup_right (spare G ne) hX hX' hB

theorem missing_hide_widen (ne : ∀ m n, h m ≠ k n) (X X' B : G.Sub) (hX : X.FinDeg := by finite_degree)
    (hX' : X'.FinDeg := by finite_degree) (hB : B.FinDeg := by finite_degree) :
    missing ((hide G h).sub X) (widen h k X' B) = (1 - val B) * missing X X' := by
  simpa [spare_left, spare_right, relVal] using missing_inf_sup (spare G ne) hX hX' .top hB

abbrev joint (B B' : G.Sub) : G.Sub := (G.rename even).sub B ⊔ (G.rename odd).sub B'

theorem one_sub_val_sup (ne : ∀ m n, h m ≠ k n) (B B' : G.Sub) :
    1 - val ((G.rename h).sub B ⊔ (G.rename k).sub B') = (1 - val B) * (1 - val B') := by
  simpa using (G.tensorOn h k ne).dim_sub_val_sup B B'

theorem IsSummand.bot : IsSummand (⊥ : G.Sub) := ⟨⟨.bot, by simp⟩, by simp, ⊤, isCompl_bot_top, .top, by simp⟩

theorem IsSummand.joint (hB : IsSummand B) (hB' : IsSummand B') : IsSummand (joint B B') := by
  obtain ⟨C, c, hC⟩ := hB.exists_compl
  obtain ⟨C', c', hC'⟩ := hB'.exists_compl
  refine ⟨((G.rename _).degGE_sub hB.1).sup_zero ((G.rename _).degGE_sub hB'.1), ?_, _, .symm (.of_eq ?_ ?_),
    ((G.rename even).degGE_sub hC).inf_zero ((G.rename odd).degGE_sub hC')⟩
  · rw [← sub_pos, one_sub_val_sup even_ne_odd]
    exact mul_pos (sub_pos.2 hB.2) (sub_pos.2 hB'.2)
  · simpa [c.symm.inf_eq_bot, c'.symm.inf_eq_bot, G.left_eq, G.right_eq] using G.tensor.inf_inf_sup C B C' B'
  · simpa [c.symm.sup_eq_top, c'.symm.sup_eq_top, G.left_eq, G.right_eq] using (inf_sup_kernels G.tensor C B C' B').symm

variable (G) in
@[ext] structure Source where
  kernel : G.Sub
  space : G.Sub
  summand : IsSummand kernel
  finDeg : space.FinDeg

namespace Source

variable (P Q R : Source G)

theorem finDeg_kernel : P.kernel.FinDeg := P.summand.1.1

macro_rules | `(tactic| finite_degree_step) => `(tactic| with_reducible first
  | exact Source.finDeg _ | exact Source.finDeg_kernel _)

def unit : ℝ := 1 - val P.kernel

theorem unit_pos : 0 < P.unit := sub_pos.2 P.summand.2

theorem val_lt : val P.kernel < G.dim := P.summand.2.trans_eq G.dim_eq.symm

def Full : Prop := G.tensor.right P.kernel ⊔ P.space = ⊤

def length : ℝ := missing (G.tensor.right P.kernel) P.space / P.unit

def loss : G.Sub → ℝ := lossIn G.tensor P.kernel P.space

def lossMod (B : G.Sub) : G.Sub → ℝ := lossIn (spare G even_ne_odd) R.kernel (widen odd even R.space B)

def beyond : ℝ := R.lossMod P.kernel P.space / P.unit

theorem loss_eq (S : G.Sub) : P.loss S = P.length - missing (G.tensor.left S ⊔ G.tensor.right P.kernel) P.space / P.unit := by
  rw [loss, lossIn, G.dim_eq, sub_div]; rfl

theorem loss_top : P.loss ⊤ = P.length := by simp [loss_eq]

theorem missing_kernel (ne : ∀ m n, h m ≠ k n) (hB : B.FinDeg) :
    missing (G.tensor.right ((G.rename h).sub R.kernel)) (widen h k R.space B) = (1 - val B) * R.length * R.unit := by
  rw [← both_right (.refl ℕ), missing_hide_widen ne _ _ B, length, mul_assoc, div_mul_cancel₀ _ R.unit_pos.ne']

theorem lossMod_eq (ne : ∀ m n, h m ≠ k n) (B X : G.Sub) (hB : B.FinDeg := by finite_degree) (hX : X.FinDeg := by finite_degree) :
    R.lossMod B X = (1 - val B) * R.length - missing (widen h k X R.kernel) (widen k h R.space B) / R.unit := by
  have := missing_sub (S := widen even odd X R.kernel) (T := widen odd even R.space B) (hide G (join h k ne))
    (by finite_degree) (by finite_degree)
  rw [hide_widen, hide_widen, even_trans_join, odd_trans_join] at this
  rw [this, lossMod, lossIn, spare_left, spare_right, R.missing_kernel odd_ne_even hB, G.dim_eq, sub_div, ← unit,
    mul_div_cancel_right₀ _ R.unit_pos.ne']

theorem beyond_eq (ne : ∀ m n, h m ≠ k n) :
    P.beyond R = R.length - missing (widen h k P.space R.kernel) (widen k h R.space P.kernel) / (P.unit * R.unit) := by
  have := P.unit_pos
  rw [beyond, R.lossMod_eq ne P.kernel P.space, ← unit]
  field_simp

theorem beyond_add_length : P.beyond R + P.length = R.beyond P + R.length := by
  rw [P.beyond_eq R even_ne_odd, R.beyond_eq P odd_ne_even, missing_comm]; ring

theorem lossMod_left (hB : B.FinDeg) (hS : S.FinDeg) : R.lossMod B (G.tensor.left S) = (1 - val B) * R.loss S := by
  have : widen even odd (G.tensor.left S) R.kernel = (hide G odd).sub (G.tensor.left S ⊔ G.tensor.right R.kernel) := by simp [widen]
  rw [R.lossMod_eq even_ne_odd B (G.tensor.left S), this, missing_hide_widen odd_ne_even _ _ B, loss_eq]; ring

theorem lossMod_widen (ne : ∀ m n, h m ≠ k n) (hB : B.FinDeg) (hB' : B'.FinDeg) (hX : X.FinDeg) :
    R.lossMod ((G.rename h).sub B ⊔ (G.rename k).sub B') (widen h k X B') = (1 - val B') * R.lossMod B X := by
  have ne' (m n) : both h (.refl ℕ) m ≠ k.trans even n := by
    have := ne (m / 2) n
    simp only [both_apply, Function.Embedding.trans_apply, even_apply]
    split_ifs <;> omega
  have := missing_widen ne' (widen even odd X R.kernel) (widen odd even R.space B) B'
  rw [R.lossMod_eq even_ne_odd B X, R.lossMod_eq even_ne_odd _ (widen h k X B'), one_sub_val_sup ne, mul_sub (1 - val B'),
    ← mul_div_assoc, ← this]
  congr 1
  · ring
  congr 2 <;> simp only [widen, map_sup, both_right, G.rename_rename_sub, both_trans, even_trans_both, odd_trans_both,
    natEmbedding_refl_trans] <;> ac_rfl

variable {P Q} in
theorem beyond_of_hide (h : ℕ ↪ ℕ) (ker : Q.kernel = (G.rename h).sub P.kernel) (space : Q.space = (hide G h).sub P.space) :
    Q.beyond R = P.beyond R := by
  rw [Q.beyond_eq R even_ne_odd, P.beyond_eq R (h := h.trans even) (k := odd) fun _ _ => even_ne_odd _ _]
  simp only [unit, ker, space, widen, G.rename_rename_sub, both_trans, natEmbedding_refl_trans, Embedding.val_sub]

variable {R}

theorem Full.widen (full : R.Full) (h k) (B : G.Sub) : G.tensor.right ((G.rename h).sub R.kernel) ⊔ widen h k R.space B = ⊤ := by
  rw [← sup_assoc, ← both_right (.refl ℕ), ← map_sup, full, map_top, top_sup_eq]

theorem Full.isLoss (full : R.Full) : IsLoss R.loss := isLoss_lossIn _ R.val_lt full

theorem Full.isLoss_mod (full : R.Full) (B : G.Sub) (hB : B.FinDeg := by finite_degree) : IsLoss (R.lossMod B) :=
  isLoss_lossIn _ R.val_lt (by rw [spare_right, full.widen])

theorem Full.lossMod_kernel (full : R.Full) (le : B' ≤ B) (hB : B.FinDeg := by finite_degree)
    (hB' : B'.FinDeg := by finite_degree) : R.lossMod B (G.tensor.right B') = 0 := by
  refine lossIn_eq_zero _ R.val_lt (by rw [spare_right, full.widen]) (A := (spare G even_ne_odd).left (G.tensor.right B'))
    (le_sup_of_le_right ?_) rfl (missing_left_right _ (by finite_degree) R.finDeg_kernel)
  rw [spare_left, both_right]
  exact G.tensor.right_mono (OrderHomClass.mono _ le)

theorem Full.beyond_nonneg (full : R.Full) (P : Source G) : 0 ≤ P.beyond R :=
  div_nonneg ((full.isLoss_mod P.kernel).nonneg P.space) P.unit_pos.le

theorem Full.missing_fibre (full : R.Full) (P : Source G) (ne : ∀ m n, h m ≠ k n) :
    missing (NewPlaces.widen h k P.space R.kernel ⊓ NewPlaces.widen k h R.space P.kernel) (G.tensor.right ((G.rename k).sub R.kernel)) =
      P.unit * R.unit * P.beyond R := by
  have split := missing_split (S := NewPlaces.widen h k P.space R.kernel) le_sup_right (le_top.trans (full.widen k h P.kernel).ge)
  rw [R.missing_kernel (fun _ _ => (ne _ _).symm) P.finDeg_kernel, ← unit] at split
  rw [P.beyond_eq R ne, mul_sub, mul_div_cancel₀ _ (mul_pos P.unit_pos R.unit_pos).ne', missing_comm]
  linarith

abbrev fst : G.Sub := widen even odd P.space Q.kernel

@[inherit_doc fst] abbrev snd : G.Sub := widen odd even Q.space P.kernel

theorem lossMod_fst (R : Source G) : R.lossMod (joint P.kernel Q.kernel) (P.fst Q) = P.unit * Q.unit * P.beyond R := by
  have := P.unit_pos
  rw [R.lossMod_widen even_ne_odd P.finDeg_kernel Q.finDeg_kernel P.finDeg, beyond, ← unit]; field_simp

theorem lossMod_snd (R : Source G) : R.lossMod (joint P.kernel Q.kernel) (P.snd Q) = P.unit * Q.unit * Q.beyond R := by
  have := Q.unit_pos
  rw [joint, sup_comm, R.lossMod_widen odd_ne_even Q.finDeg_kernel P.finDeg_kernel Q.finDeg, beyond, ← unit]; field_simp

theorem missing_fst_snd : missing (P.fst Q) (P.snd Q) = P.unit * Q.unit * (Q.length - P.beyond Q) := by
  rw [P.beyond_eq Q even_ne_odd, sub_sub_cancel, mul_div_cancel₀ _ (mul_pos P.unit_pos Q.unit_pos).ne']

abbrev meet : Source G := ⟨joint P.kernel Q.kernel, P.fst Q ⊓ P.snd Q, P.summand.joint Q.summand, by finite_degree⟩

theorem unit_meet : (P.meet Q).unit = P.unit * Q.unit := one_sub_val_sup even_ne_odd ..

theorem meet_beyond_le (full : R.Full) : (P.meet Q).beyond R ≤ P.beyond R ∧ (P.meet Q).beyond R ≤ Q.beyond R := by
  have f := full.isLoss_mod (joint P.kernel Q.kernel)
  rw [beyond, div_le_iff₀' (unit_pos _), div_le_iff₀' (unit_pos _), unit_meet, ← lossMod_fst, ← lossMod_snd]
  exact ⟨f.mono inf_le_left, f.mono inf_le_right⟩

variable {Q}

theorem beyond_triangle (hQ : Q.Full) (hR : R.Full) : P.beyond R ≤ P.beyond Q + Q.beyond R := by
  have f := hR.isLoss_mod (joint P.kernel Q.kernel)
  have h₁ := f.sup_le (P.fst Q ⊓ P.snd Q) (G.tensor.right ((G.rename odd).sub Q.kernel))
  have h₂ := f.mono (inf_le_right : P.fst Q ⊓ P.snd Q ≤ _)
  rw [sup_comm (_ ⊓ _), sup_inf_of_full (hQ.widen ..) le_sup_right, hR.lossMod_kernel (B := joint P.kernel Q.kernel) le_sup_right,
    hQ.missing_fibre P even_ne_odd, lossMod_fst] at h₁
  rw [lossMod_snd] at h₂
  exact le_of_mul_le_mul_left (by linarith) (mul_pos P.unit_pos Q.unit_pos)

variable {P}

theorem Full.meet (hP : P.Full) (hQ : Q.Full) : (P.meet Q).Full := by
  rw [Full, map_sup, sup_assoc, sup_inf_of_full (hQ.widen ..) le_sup_right, hP.widen]

theorem length_meet_le (hP : P.Full) (hQ : Q.Full) : (P.meet Q).length ≤ P.length + P.beyond Q := by
  have ker : G.tensor.right (joint P.kernel Q.kernel) = widen even odd (G.tensor.right P.kernel) Q.kernel := by simp [widen]
  have h₁ := missing_le_add (K := P.fst Q ⊓ P.snd Q) ((sup_comm ..).trans (hP.meet hQ)) (G.tensor.right_mono le_sup_right)
  rw [sup_inf_of_full (hQ.widen ..) le_sup_right, missing_comm (G.tensor.right _), hQ.missing_fibre P even_ne_odd] at h₁
  rw [length, div_le_iff₀' (unit_pos _), unit_meet, missing_comm]
  refine h₁.trans_eq ?_
  have := P.unit_pos
  rw [ker, missing_widen even_ne_odd _ _ Q.kernel, missing_comm, length, ← unit]
  field_simp

theorem beyond_meet_le (hP : P.Full) (hQ : Q.Full) (hR : R.Full) : R.beyond (P.meet Q) ≤ R.beyond P + R.beyond Q := by
  have h := (hR.isLoss_mod (joint P.kernel Q.kernel)).liouville (S := P.fst Q) (T := P.snd Q) (by finite_degree) (by finite_degree)
  rw [full_mono (hQ.widen ..) le_sup_right, lossMod_fst, lossMod_snd, missing_fst_snd, ← map_top G.tensor.left,
    R.lossMod_left (by finite_degree) .top, loss_top, one_sub_val_sup even_ne_odd, ← unit, ← unit] at h
  have : (P.meet Q).beyond R ≤ P.beyond R + Q.beyond R + Q.length - P.beyond Q - R.length := by
    rw [beyond, div_le_iff₀' (unit_pos _), unit_meet]; linarith
  linarith [length_meet_le hP hQ, R.beyond_add_length P, R.beyond_add_length Q, R.beyond_add_length (P.meet Q)]

abbrev part (P : Source G) (X : G.Sub) (hX : X.FinDeg := by finite_degree) : Source G := ⟨P.kernel, X, P.summand, hX⟩

theorem part_left_beyond (P R : Source G) (hS : S.FinDeg) : (P.part (G.tensor.left S)).beyond R = R.loss S := by
  rw [beyond, R.lossMod_left P.finDeg_kernel hS]; exact mul_div_cancel_left₀ _ P.unit_pos.ne'

theorem loss_le (hQ : Q.Full) (hR : R.Full) (hS : S.FinDeg) : R.loss S ≤ Q.loss S + Q.beyond R := by
  simpa only [part_left_beyond _ _ hS] using (Q.part (G.tensor.left S)).beyond_triangle hQ hR

theorem part_sup_beyond_le (P : Source G) (hR : R.Full) (hX : X.FinDeg) (hX' : X'.FinDeg) (apart : missing X X' = 0) :
    (P.part (X ⊔ X')).beyond R ≤ (P.part X).beyond R + (P.part X').beyond R := by
  refine (div_le_div_of_nonneg_right ?_ P.unit_pos.le).trans (add_div ..).le
  simpa [apart] using (hR.isLoss_mod P.kernel).sup_le X X'

def IsSum (U P Q : Source G) : Prop := ∃ (A A' : G.Sub) (_ : A.FinDeg) (_ : A'.FinDeg), U = U.part (A ⊔ A') ∧ missing A A' = 0 ∧
  ∀ R : Source G, R.Full → (U.part A).beyond R = P.beyond R ∧ (U.part A').beyond R = Q.beyond R

theorem IsSum.beyond_le {U : Source G} (h : U.IsSum P Q) (hR : R.Full) :
    P.beyond R ≤ U.beyond R ∧ Q.beyond R ≤ U.beyond R ∧ U.beyond R ≤ P.beyond R + Q.beyond R := by
  obtain ⟨A, A', hA, hA', eq, apart, same⟩ := h
  have f := hR.isLoss_mod U.kernel
  rw [← (same R hR).1, ← (same R hR).2, congrArg (beyond · R) eq]
  exact ⟨div_le_div_of_nonneg_right (f.mono le_sup_left) U.unit_pos.le,
    div_le_div_of_nonneg_right (f.mono le_sup_right) U.unit_pos.le, part_sup_beyond_le U hR hA hA' apart⟩

variable (G) in
theorem exists_lines : ∃ a b c : G.Sub, a.DegGE 0 ∧ b.DegGE 0 ∧ IsSummand c ∧ IsCompl a b ∧ IsCompl a c ∧ IsCompl b c ∧ val a = val c := by
  obtain ⟨c, h⟩ := G.exists_constants 2 two_pos
  let l (t : ℚ) := c (Submodule.span ℚ {![1, t]})
  have half t : val (l t) = 1 / 2 := by rw [(h _).1, finrank_span_singleton (by simp)]; norm_num
  have compl {s t} (ne : s ≠ t) : IsCompl (l s) (l t) := by
    have inf : l s ⊓ l t = ⊥ := by
      rw [← map_inf, ← map_bot c, Disjoint.eq_bot]
      refine Submodule.disjoint_span_singleton_of_notMem ?_
      simpa [Submodule.mem_span_singleton] using ne
    refine .of_eq inf (eq_of_le_of_val_le le_top ?_)
    have := val_sup_add_val_inf (l s) (l t)
    simp only [inf, half, Bundle.val_top, Bundle.val_bot, G.dim_eq] at this ⊢
    linarith
  exact ⟨l 0, l 1, l 2, (h _).2, (h _).2, ⟨(h _).2, by norm_num [half], l 0, compl (by norm_num), (h _).2⟩,
    compl (by norm_num), compl (by norm_num), compl (by norm_num), by rw [half, half]⟩

theorem exists_sum (P : Source G) (span : X ⊔ X' = ⊤) (hX : X.FinDeg := by finite_degree) (hX' : X'.FinDeg := by finite_degree) :
    ∃ U : Source G, U.Full ∧ U.IsSum (P.part X) (P.part X') ∧ U.length ≤ missing X X' / P.unit ∧
      (P.kernel = ⊥ → missing X X' ≤ U.length) ∧
      ∀ {S}, S.FinDeg → G.tensor.left S ⊔ G.tensor.right P.kernel ∈ ({X, X'} : Set _) → U.loss S = 0 := by
  obtain ⟨a, b, c, ha, hb, hc, cab, cac, cbc, same⟩ := exists_lines G
  have ab := cab.inf_eq_bot
  have ac := cac.sup_eq_top
  have bc := cbc.sup_eq_top
  have fa := ha.1
  have fb := hb.1
  have fc := hc.1.1
  have pos := sub_pos.2 hc.2
  have tl := spare_left (G := G) even_ne_odd
  have tr := spare_right (G := G) even_ne_odd
  generalize spare G even_ne_odd = t at tl tr
  let U : Source G := ⟨joint P.kernel c, t.left X ⊓ t.right a ⊔ t.left X' ⊓ t.right b, P.summand.joint hc, by finite_degree⟩
  have ker : G.tensor.right U.kernel = t.left (G.tensor.right P.kernel) ⊔ t.right c := by simp [U, tl, tr]
  have un : U.unit = P.unit * (1 - val c) := one_sub_val_sup even_ne_odd ..
  have full : t.right c ⊔ U.space = ⊤ := by
    rw [sup_comm, sup_sup_distrib_right, inf_sup_of_full t X ac, inf_sup_of_full t X' bc, t.sup_sup_sup, span]; simp
  have le : t.right c ≤ G.tensor.right U.kernel := ker ▸ le_sup_right
  have key {Y e : G.Sub} (hY : Y.FinDeg) (fe : e.FinDeg) (he : e.DegGE 0) (ec : e ⊔ c = ⊤) (sub : t.left Y ⊓ t.right e ≤ U.space) :
      (∀ R : Source G, R.Full → (U.part (t.left Y ⊓ t.right e)).beyond R = (P.part Y).beyond R) ∧ lossIn t c U.space Y = 0 ∧
      ∀ {S}, S.FinDeg → G.tensor.left S ⊔ G.tensor.right P.kernel = Y → U.loss S = 0 := by
    have apart := missing_inf_kernel t (missing_of_degGE he hc.1) Y
    refine ⟨fun R hR => ?_, lossIn_eq_zero t (by simpa using hc.2) full sub (inf_sup_of_full t Y ec) apart, fun {S} hS eq => ?_⟩
    · change R.lossMod U.kernel _ / U.unit = R.lossMod P.kernel Y / P.unit
      rw [← (hR.isLoss_mod U.kernel).sup_eq (by rw [tr]; exact hR.lossMod_kernel le_sup_right) apart, inf_sup_of_full t Y ec, tl, tr,
        R.lossMod_widen even_ne_odd P.finDeg_kernel fc hY, un]
      field_simp
    · refine lossIn_eq_zero _ U.val_lt (full_mono full le) sub ?_ ?_
      · rw [ker, sup_left_comm, inf_sup_of_full t Y ec, ← eq, map_sup, tl (G.tensor.left S), both_left, G.rename_refl,
          Embedding.refl_sub]
        order
      · rw [ker, missing_inf_sup t hY (by finite_degree) fe fc, missing_of_degGE he hc.1, missing_of_ge (eq ▸ le_sup_right)]; ring
  obtain ⟨a₁, a₂, a₃⟩ := key hX fa ha ac le_sup_left
  obtain ⟨b₁, b₂, b₃⟩ := key hX' fb hb bc le_sup_right
  refine ⟨U, full_mono full le, ⟨_, _, _, _, rfl, missing_eq_zero ?_, fun R h => ⟨a₁ R h, b₁ R h⟩⟩, ?_, fun zero => ?_,
    fun hS h => h.elim (a₃ hS) (b₃ hS)⟩
  · rw [← missing_inf_kernel t (missing_of_degGE hb ha) X', missing_comm _ (t.right a)]
    exact missing_mono inf_le_right (by rw [inf_left_comm, ← map_inf, ab]; simp)
  · have := (isLoss_lossIn t (by simpa using hc.2) full).sup_le X X'
    rw [a₂, b₂, span] at this
    rw [length, un, mul_comm, ← div_div]
    refine div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right (missing_anti le (le_top.trans full.ge)) pos.le).trans ?_) P.unit_pos.le
    simpa [lossIn] using this
  · have ca := cac.symm.sup_eq_top
    have ba : t.right b ⊔ t.right a = ⊤ := by rw [← map_sup, cab.symm.sup_eq_top, map_top]
    have h₁ := missing_split (S' := t.left X ⊓ t.right c) (S := t.left X ⊔ t.right b) (T := t.left X' ⊔ t.right a) (by order)
      (by rw [← inf_sup_kernels, span, ca]; simp)
    have h₂ : missing (t.left X ⊔ t.right b) (t.left X' ⊔ t.right a) ≤ 0 :=
      (missing_anti le_sup_right (by order)).trans ((missing_anti_right le_sup_right (by order)).trans
        (by rw [tr, tr, G.right_eq]; exact (missing_of_degGE ((G.rename _).degGE_sub ((G.rename _).degGE_sub hb))
          ((G.rename _).degGE_sub ((G.rename _).degGE_sub ha))).le))
    have h₃ := missing_mono (T := (t.left X ⊔ t.right b) ⊓ (t.left X' ⊔ t.right a)) (inf_le_right : t.left X ⊓ t.right c ≤ _)
      (by rw [← inf_assoc, t.right_inf_sup, cbc.symm.inf_eq_bot, map_bot, sup_bot_eq]; exact inf_le_left)
    have h₄ := missing_anti_right (T := (t.left X ⊔ t.right b) ⊓ (t.left X' ⊔ t.right a)) (T' := U.space)
      (by dsimp only [U]; order) (le_top.trans full.ge)
    rw [missing_inf_sup t hX hX' fc fa, missing_of_degGE hc.1 ha, relVal_eq_val_sup_sub, ca, same, Bundle.val_top, G.dim_eq] at h₁
    rw [length, le_div_iff₀ U.unit_pos, un, ker, unit, zero, map_bot, map_bot, bot_sup_eq, Bundle.val_bot]
    linarith

end Source

end FontaineMazurTheory.Local.NewPlaces
