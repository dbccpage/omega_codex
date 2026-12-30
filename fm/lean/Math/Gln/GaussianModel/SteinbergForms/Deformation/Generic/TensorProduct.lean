import Gln.GaussianModel.SteinbergForms.Deformation.ColengthCost.Corank

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree.Half SteinbergRankThree.Half.Coef Matrix
open SteinbergRankThree (AdicField Entries ordOp)
open scoped Kronecker NNReal

attribute [-instance] NumberField.IsCMField.starRing

section
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α β P ι κ : Type} [Leaf P] {Y : Set P} {𝕜 𝕜' : Coef}
  {C C' : ℕ} {η η' ε ε' θ : ℝ} {z : P} {i : σ}

theorem span_le_enlarge {s t : Set (ι → Cl)} (l : 𝕜 ≤ 𝕜') (h : Submodule.span 𝕜.int s ≤ .span _ t) : Submodule.span 𝕜'.int s ≤ .span _ t :=
  Submodule.span_le.2 fun _ m => Submodule.span_induction (fun _ m => Submodule.subset_span m) (zero_mem _) (fun _ _ _ _ => add_mem)
    (fun c _ _ => Submodule.smul_mem _ (⟨c, l c.2.1, c.2.2⟩ : 𝕜'.int)) (h (Submodule.subset_span m))

section
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (N : Submodule 𝕜.int (ι × κ → Cl))

theorem exists_columns_left : ∃ M, ∀ a : Matrix ι ι Cl, 𝕜.columns (a ⊗ₖ (1 : Matrix κ κ Cl)) ≤ N ↔ 𝕜.columns a ≤ M :=
  ⟨⨅ v, N.comap (.pi fun p => (1 : Matrix κ κ Cl) p.2 v • LinearMap.proj p.1), fun a => by
    simp only [columns_le, Prod.forall, Submodule.mem_iInf, Submodule.mem_comap]; congr! 3; ext; simp [mul_comm]⟩

theorem exists_columns_right : ∃ M, ∀ a : Matrix κ κ Cl, 𝕜.columns ((1 : Matrix ι ι Cl) ⊗ₖ a) ≤ N ↔ 𝕜.columns a ≤ M :=
  ⟨⨅ v, N.comap (.pi fun p => (1 : Matrix ι ι Cl) p.1 v • LinearMap.proj p.2), fun a => by
    simp only [columns_le, Prod.forall, Submodule.mem_iInf, Submodule.mem_comap]; exact forall_comm⟩

theorem columns_coeff_kronecker {A : Matrix ι ι (MvPowerSeries (Var P) Cl)} {B : Matrix κ κ _} {d}
    (h : ∀ a ≤ d, ∀ b ≤ d, 𝕜.columns (A.map (·.coeff a) ⊗ₖ B.map (·.coeff b)) ≤ N) : 𝕜.columns ((A ⊗ₖ B).map (·.coeff d)) ≤ N := columns_le.2 fun w => by
  classical
  convert N.sum_mem (t := Finset.HasAntidiagonal.antidiagonal d) fun p m =>
    have e := Finset.HasAntidiagonal.mem_antidiagonal.1 m
    h p.1 (e ▸ le_self_add) p.2 (e ▸ le_add_self) (col_mem _ w)
  ext; simp [MvPowerSeries.coeff_mul]

theorem expand_left (a : P → Matrix ι ι Cl) : expand C z (a · ⊗ₖ (1 : Matrix κ κ Cl)) = expand C z a ⊗ₖ 1 := by
  refine Matrix.ext fun u v => ?_; by_cases e : u.2 = v.2 <;> simp [expand, e, taylor_const, one_apply]

theorem expand_right (a : P → Matrix κ κ Cl) : expand C z ((1 : Matrix ι ι Cl) ⊗ₖ a ·) = 1 ⊗ₖ expand C z a := by
  refine Matrix.ext fun u v => ?_; by_cases e : u.1 = v.1 <;> simp [expand, e, taylor_const, one_apply]

end

theorem Fibre.le_of_rel [Fintype α] [Fintype β] (p : Fibre σ α) {r : β → p.End} (i : ∀ j, IsInt (r j))
    (h : ∀ j, ∀ᶠ i in σ.𝒰, 𝕜.columns (r j i) ≤ ⨆ j, 𝕜.columns (p.rel j i)) : p.ThetaConfigurationLe K ⟨p.toSpace, p.gen, β, r, p.int_gen, i⟩ θ 0 := fun X Z x _ _ => by
  obtain ⟨R, -, g⟩ := p.exists_fits X Z
  have w := within_of_le x
  let q : Fibre σ α := ⟨p.toSpace, p.gen, β, r, p.int_gen, i⟩
  have l : q.sum R Z ≤ p.sum R Z := sup_le_sup_right (Finset.sup_le fun j _ => lattice_ordOp_le R (fun j => (p.int_rel j).ordinary) (h j)) _
  rw [p.cost_colength_eq_of_fits g w, q.cost_colength_eq_of_fits (R := R) g w, zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_left (len_mono_right (ball 0) (sup_le_sup_left l X) (w.mono le_rfl le_sup_left)) p.size_pos.le

namespace Motion
variable (M : Motion σ α Y) (N : Motion σ β Y)

abbrev tens : Motion σ (α ⊕ β) Y where
  toSpace := M.toSpace.tens N.toSpace
  gen a z := a.elim (fun a i => M.gen a z i ⊗ₖ 1) fun b i => 1 ⊗ₖ N.gen b z i
  Rel := M.Rel ⊕ N.Rel
  rel a z := a.elim (fun a i => M.rel a z i ⊗ₖ 1) fun b i => 1 ⊗ₖ N.rel b z i
  int := by
    obtain ⟨⟨𝕜, a⟩, 𝕜', b⟩ := And.intro M.int N.int
    have o {ι : Type} [DecidableEq ι] (u v : ι) : (fun _ => (1 : Matrix ι ι Cl) u v) ∈ Integral (𝕜 ⊔ 𝕜') Y := by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    have a (j i u v) : _ ∈ Integral (𝕜 ⊔ 𝕜') Y := ⟨(a j i u v).1.mono le_sup_left, (a j i u v).2⟩
    have b (j i u v) : _ ∈ Integral (𝕜 ⊔ 𝕜') Y := ⟨(b j i u v).1.mono le_sup_right, (b j i u v).2⟩
    refine ⟨𝕜 ⊔ 𝕜', ?_⟩
    rintro ((j | j) | j | j) i u v
    exacts [mul_mem (a (.inl j) i u.1 v.1) (o u.2 v.2), mul_mem (o u.1 v.1) (b (.inl j) i u.2 v.2),
      mul_mem (a (.inr j) i u.1 v.1) (o u.2 v.2), mul_mem (o u.1 v.1) (b (.inr j) i u.2 v.2)]

variable {M N}

theorem Trivial.mono {s U} (h : M.Trivial C η ε z s 𝕜 i U) (c₀ : C ≤ C') (e : η' ≤ η) (l : 𝕜 ≤ 𝕜') : ∃ U, M.Trivial C' η' ε z s 𝕜' i U := by
  obtain ⟨c, rfl⟩ := exists_add_of_le c₀
  let φ := MvPowerSeries.rescale fun _ : Var P => (SteinbergRankThree.Datum.ℓ : Cl) ^ c
  have k (A : Matrix (M.Row i) (M.Row i) _) (d) : (A.map φ).map (·.coeff d) = ((SteinbergRankThree.Datum.ℓ : 𝕜'.int) ^ c) ^ d.degree • A.map (·.coeff d) := by
    ext; simp [φ, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, Subring.smul_def]
  have x (a) (d) : 𝕜'.columns ((U.map φ * expand (C + c) z a).map (·.coeff d)) ≤ 𝕜'.columns ((U * expand C z a).map (·.coeff d)) := by
    rw [show expand (C + c) z a = (expand C z a).map φ from Matrix.ext fun _ _ => by simp [expand, φ, MvPowerSeries.rescale_rescale, pow_add, Pi.mul_def],
      ← Matrix.map_mul, k]
    exact columns_le.2 fun w => Submodule.smul_mem _ _ (col_mem _ w)
  refine ⟨U.map φ, by rw [k]; simpa using h.zero, fun d u v => ?_, fun a d o => (x ..).trans ?_, fun j d o => (x ..).trans ?_⟩
  · rw [k]; exact mul_mem (Subtype.property _) ⟨l (h.int d u v).1, (h.int d u v).2⟩
  · have := h.gen a (d := d) (by grw [← e, ← o])
    simp only [columns, ← Submodule.span_iUnion, ← Submodule.span_union] at this ⊢; exact span_le_enlarge l this
  · have := h.rel j (d := d) (by grw [← e, ← o])
    simp only [columns, ← Submodule.span_iUnion, ← Submodule.span_union] at this ⊢; exact span_le_enlarge l this

theorem Trivial.tens {s t r U V} (h : M.Trivial C η ε z s 𝕜 i U) (k : N.Trivial C η ε' z t 𝕜 i V)
    (l : 𝕜.columns (s i ⊗ₖ (1 : Matrix (N.Row i) (N.Row i) Cl)) ⊔ 𝕜.columns ((1 : Matrix (M.Row i) (M.Row i) Cl) ⊗ₖ t i) ≤ 𝕜.columns (r i)) :
    (M.tens N).Trivial C η (ε + ε') z r 𝕜 i (U ⊗ₖ V) := by
  have le {a d : Var P →₀ ℕ} (o : d.degree < η * σ.N i) (l : a ≤ d) : a.degree < η * σ.N i := o.trans_le' (mod_cast Finsupp.degree_mono l)
  have left {E : Submodule 𝕜.int _} (e : 𝕜.columns (r i) ⊔ ⨆ j, 𝕜.columns ((M.tens N).rel j z i) ≤ E) {a : P → Matrix (M.Row i) (M.Row i) Cl} {b : Matrix _ (M.Row i) Cl}
      (x : 𝕜.columns (b ⊗ₖ (1 : Matrix (N.Row i) (N.Row i) Cl)) ≤ E) (y : ∀ {d : Var P →₀ ℕ}, d.degree < η * σ.N i →
        𝕜.columns ((U * expand C z a).map (·.coeff d)) ≤ 𝕜.columns b ⊔ (𝕜.columns (s i) ⊔ ⨆ j, 𝕜.columns (M.rel j z i))) {d : Var P →₀ ℕ}
      (o : d.degree < η * σ.N i) : 𝕜.columns ((U ⊗ₖ V * expand C z (a · ⊗ₖ (1 : Matrix (N.Row i) (N.Row i) Cl))).map (·.coeff d)) ≤ E := by
    obtain ⟨F, f⟩ := exists_columns_left E
    simp only [sup_le_iff, iSup_le_iff] at e l
    rw [expand_left, ← mul_kronecker_mul, mul_one]
    refine columns_coeff_kronecker _ fun c p d _ => le_trans ?_ ((f _).2 ((y (le o p)).trans
      (sup_le ((f _).1 x) (sup_le ((f _).1 (l.1.trans e.1)) (iSup_le fun j => (f _).1 (e.2 (.inl j)))))))
    refine le_of_eq_of_le ?_ (columns_mul_le (b := (1 : Matrix (M.Row i) (M.Row i) Cl) ⊗ₖ V.map (·.coeff d)) fun _ _ => mul_mem (Entries.one ..) (k.int ..))
    rw [← mul_kronecker_mul, mul_one, one_mul]
  have right {E : Submodule 𝕜.int _} (e : 𝕜.columns (r i) ⊔ ⨆ j, 𝕜.columns ((M.tens N).rel j z i) ≤ E) {a : P → Matrix (N.Row i) (N.Row i) Cl} {b : Matrix _ (N.Row i) Cl}
      (x : 𝕜.columns ((1 : Matrix (M.Row i) (M.Row i) Cl) ⊗ₖ b) ≤ E) (y : ∀ {d : Var P →₀ ℕ}, d.degree < η * σ.N i →
        𝕜.columns ((V * expand C z a).map (·.coeff d)) ≤ 𝕜.columns b ⊔ (𝕜.columns (t i) ⊔ ⨆ j, 𝕜.columns (N.rel j z i))) {d : Var P →₀ ℕ}
      (o : d.degree < η * σ.N i) : 𝕜.columns ((U ⊗ₖ V * expand C z ((1 : Matrix (M.Row i) (M.Row i) Cl) ⊗ₖ a ·)).map (·.coeff d)) ≤ E := by
    obtain ⟨F, f⟩ := exists_columns_right E
    simp only [sup_le_iff, iSup_le_iff] at e l
    rw [expand_right, ← mul_kronecker_mul, mul_one]
    refine columns_coeff_kronecker _ fun d _ c p => le_trans ?_ ((f _).2 ((y (le o p)).trans
      (sup_le ((f _).1 x) (sup_le ((f _).1 (l.2.trans e.1)) (iSup_le fun j => (f _).1 (e.2 (.inr j)))))))
    refine le_of_eq_of_le ?_ (columns_mul_le (b := U.map (·.coeff d) ⊗ₖ (1 : Matrix (N.Row i) (N.Row i) Cl)) fun _ _ => mul_mem (h.int ..) (Entries.one ..))
    rw [← mul_kronecker_mul, mul_one, one_mul]
  refine ⟨?_, fun d u v => ?_, Sum.rec (fun a _ => left le_sup_right le_sup_left (h.gen a)) fun a _ => right le_sup_right le_sup_left (k.gen a),
    Sum.rec (fun j _ => left le_rfl (b := 0) (by simp) fun o => le_sup_of_le_right (h.rel j o))
      fun j _ => right le_rfl (b := 0) (by simp) fun o => le_sup_of_le_right (k.rel j o)⟩
  · obtain ⟨⟨e, a, b⟩, f, c, d⟩ := And.intro h.zero k.zero
    refine ⟨e + f, by push_cast; linarith, .trans (b := U.map (·.coeff 0) ⊗ₖ V.map (·.coeff 0)) (by ext; simp) ?_⟩
    rw [b, d, smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul, pow_add]
  · classical
    simp only [map_apply, kroneckerMap_apply, MvPowerSeries.coeff_mul]; exact sum_mem fun _ _ => mul_mem (h.int _ u.1 v.1) (k.int _ u.2 v.2)

theorem Presents.tens [Fintype α] [Fintype β] {p q} {c : ℝ} (h : M.Presents K p θ ε) (k : N.Presents K q θ ε') (e : 0 ≤ ε) (e' : 0 ≤ ε')
    (b : ∀ z ∈ Y, (p z).size ≤ c ∧ (q z).size ≤ c) : (M.tens N).Presents K (fun z => (p z).tens (q z)) θ (c * ε + (M.size + c) * ε') := by
  have ms := M.size_pos
  obtain ⟨⟨C, η, a, x⟩, C', η', a', y⟩ := And.intro h.slow k.slow
  refine ⟨fun z m => (((k.le z m).tens_right e' (M.fibre m)).trans ((h.le z m).tens_left e (q z))).mono ?_, C ⊔ C', η ⊓ η', lt_min a a', fun z m => ?_⟩
  · dsimp only; nlinarith [b z m, (p z).size_pos]
  obtain ⟨⟨s, i, l, 𝕜₁, x⟩, t, j, l', 𝕜₂, y⟩ := And.intro (x z m) (y z m)
  have i' := i.kronecker (IsInt.one (ι := N.Row))
  have j' := (IsInt.one (ι := M.Row)).kronecker j
  obtain ⟨𝕜, l₁, l₂, u, v⟩ := ((eventually_ge_atTop 𝕜₁).and ((eventually_ge_atTop 𝕜₂).and (i'.eventually.and j'.eventually))).exists
  have cube {i} {a : Matrix ((M.tens N).Row i) ((M.tens N).Row i) Cl} : 𝕜.columns a ≤ 𝕜.cube _ 1 ↔ Entries 𝕜.int a := by
    simpa using columns_le_cube' (a := a) (one_mem 𝕜) one_ne_zero
  have w := (u.and v).mono fun _ h => sup_le (cube.2 h.1) (cube.2 h.2)
  obtain ⟨r, f⟩ := skolem.1 (w.mono fun _ h => exists_columns h (one_mem _))
  have o : IsInt r := ⟨𝕜, (f.and w).mono fun _ h => cube.1 (h.1.trans_le h.2)⟩
  have le := Fibre.le_of_rel (K := K) (𝕜 := 𝕜) (θ := θ) ((M.spared m i).tens (N.spared m j)) ((M.tens N).spared m o).int_rel <| by
    rintro (_ | n | n)
    exacts [f.mono fun _ f => f.trans_le (sup_le (le_iSup_of_le (.inl none) le_rfl) (le_iSup_of_le (.inr none) le_rfl)),
      .of_forall fun _ => le_iSup_of_le (.inl (some n)) le_rfl, .of_forall fun _ => le_iSup_of_le (.inr (some n)) le_rfl]
  refine ⟨r, o, (((l.tens_left e (q z)).trans (l'.tens_right e' (M.spared m i))).trans le).mono ?_, 𝕜, ?_⟩
  · dsimp only; nlinarith [b z m, (p z).size_pos]
  filter_upwards [x, y, f] with i ⟨_, x⟩ ⟨_, y⟩ f
  obtain ⟨U, x⟩ := x.mono (le_sup_left (b := C')) (inf_le_left (b := η')) l₁
  obtain ⟨V, y⟩ := y.mono (le_sup_right (a := C)) (inf_le_right (a := η)) l₂
  have h := x.tens y f.ge
  refine ⟨_, h.zero.imp fun _ => .imp_left fun l => l.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)), h.int, h.gen, h.rel⟩
  have := (p z).size_pos; have := (q z).size_pos
  rw [div_add_div _ _ (by positivity) (by positivity)]
  exact div_le_div_of_nonneg_right (by nlinarith [b z m]) (by positivity)

end Motion
end

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α β : Type} [Fintype α] [Fintype β] {R : ℕ} {B : Bounds} {r : Width}

theorem IsBounded.mem {a} (b : IsBounded 0 a) {z : Hs m} (h : z ∈ region _ 0) : a • z ∈ region (Hs m) 0 := by
  have := Lam.spread_smul_le (γ := a) (K := 1) (L := 1) (fun j k => by simpa [← NNReal.coe_le_coe] using (b j k).1)
    (fun j k => by simpa [← NNReal.coe_le_coe] using (b j k).2) z
  rw [mem_region_iff_height] at h ⊢; grw [Lam.height_le_spread z, this, h]; simp

@[simps] def Bounds.square (B : Bounds) : Bounds :=
  have := B.one_le; ⟨2 * B.C * B.C, fun ε => B.near (ε / (2 * B.C)), B.δ, by nlinarith, fun _ => B.near_mem (by positivity), B.δ_pos⟩

def Deformation.tens (X : Deformation α K R B r) (Y : Deformation β K R B r) (p : r.Pos) : Deformation (α ⊕ β) K R B.square r :=
  have le {g h z g' h' z' θ ε} (m : z ∈ region Hs₂ R) (m' : z' ∈ region Hs₂ R) (e : 0 ≤ ε) (a : (X.fibre g h z).ThetaConfigurationLe K (X.fibre g' h' z') θ ε)
      (b : (Y.fibre g h z).ThetaConfigurationLe K (Y.fibre g' h' z') θ ε) :=
    ((a.tens_left e (Y.fibre g h z)).trans (b.tens_right e _)).mono (ε' := 2 * B.C * ε) (by nlinarith [Y.size_le g h z m, X.size_le g' h' z' m'])
  have near {g h z g' h' z' θ ε ε'} (m : z ∈ region Hs₂ R) (m' : z' ∈ region Hs₂ R) (a : (X.fibre g h z).Near K (X.fibre g' h' z') θ ε)
      (b : (Y.fibre g h z).Near K (Y.fibre g' h' z') θ ε) (e : 0 ≤ ε) (f : 2 * B.C * ε = ε') :=
    Fibre.Near.mono ⟨le m m' e a.1 b.1, le m' m e a.2 b.2⟩ f.le
  have one : (1 : ℝ) ≤ B.C := mod_cast B.one_le
  have big : (B.C : ℝ) ≤ B.square.C := by rw [Bounds.square_C]; push_cast; nlinarith
  have far {a : Fin 2 → Fin n → ℝ} {b : Fin 2 → ℝ} (l : ∀ j k, a j k ≤ (ℓ : ℝ) ^ (-B.square.C - b j)) (j k) : a j k ≤ (ℓ : ℝ) ^ (-B.C - b j) :=
    (l j k).trans (Real.rpow_le_rpow_of_exponent_le SteinbergRankThree.Bop.one_lt.le (by linarith))
  have small {ε : ℝ} (e : 0 < ε) : 0 < ε / (2 * B.C) := by positivity
  { fibre g h z := (X.fibre g h z).tens (Y.fibre g h z)
    free g h z := isEmpty_sum.2 ⟨X.free g h z, Y.free g h z⟩
    size_le g h z m := by rw [Bounds.square_C]; push_cast; nlinarith [X.size_le g h z m, Y.size_le g h z m, (X.fibre g h z).size_pos]
    scalar c g h := by rw [X.scalar, Y.scalar]
    invariant γ g h z m θ t := near m m (X.invariant γ g h z m θ t) (Y.invariant γ g h z m θ t) le_rfl (by simp)
    frame j _ g h b z m n θ t := near m n (X.frame j g h b z m n θ t) (Y.frame j g h b z m n θ t) (by have := p j; positivity) (by simp [mul_assoc])
    vertex j a g h b z m n θ t := near m (mem_region_pi.2 fun k => by
        obtain rfl | e := eq_or_ne k j
        · exact region_mono R.zero_le (by simpa using b.mem n)
        · simpa [e] using mem_region_pi.1 m k) (X.vertex j g h b z m n θ t) (Y.vertex j g h b z m n θ t) le_rfl (by simp)
    slow g h z m y n θ t η e l := near n m (X.slow g h z m y n θ t η e (far l)) (Y.slow g h z m y n θ t η e (far l))
      (by positivity) (by simp [mul_assoc])
    continuous g h _ ε e u z m θ t := near m m (X.continuous g h _ (small e) u z m θ t) (Y.continuous g h _ (small e) u z m θ t)
      (by positivity) (by field_simp)
    analytic g h z m θ t ε e := by
      have := B.one_le
      obtain ⟨M, a⟩ := X.analytic g h z m θ t (ε / 2 / B.C) (by positivity)
      have := M.size_pos
      obtain ⟨N, b⟩ := Y.analytic g h z m θ t (ε / 2 / (M.size + B.C)) (by positivity)
      have := a.tens b (by positivity) (by positivity) fun z m => ⟨X.size_le g h z m.1, Y.size_le g h z m.1⟩
      rw [mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity), add_halves] at this
      exact ⟨_, this⟩ }

end SteinbergForms.Deform
