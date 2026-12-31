import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.RepresentationOrder
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.ResidueFrobeniusFixedNumbers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference
open Filter Topology Matrix

theorem jordan_finite {G : Type*} [Group G] [Finite G] {B : Subgroup G} (h : ∀ s : G, ∃ t, t⁻¹ * s * t ∈ B) : B = ⊤ := by
  classical
  have := Fintype.ofFinite G
  have := Nat.card_le_card_of_surjective
    (fun x : Option ((G ⧸ B) × {b : B // b ≠ 1}) => x.elim 1 fun x => x.1.out * x.2 * x.1.out⁻¹) fun s => by
      by_cases e : s = 1
      · exact ⟨none, e.symm⟩
      obtain ⟨t, ht⟩ := h s
      obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul B t
      refine ⟨some (t, ⟨b⁻¹ * ⟨_, ht⟩ * b, fun k => e ?_⟩), by simp [hb, mul_assoc]⟩
      simpa [mul_assoc] using congrArg (fun x : B => t * b * x * (t * b)⁻¹) k
  rw [Finite.card_option, Nat.card_prod, ← B.index_mul_card, ← Nat.card_congr (Equiv.optionSubtypeNe (1 : B)),
    Finite.card_option, ← Subgroup.index, mul_add] at this
  have p : B.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  exact Subgroup.index_eq_one.1 (by omega)

theorem jordan {G : Type*} [Group G] {B : Subgroup G} [B.FiniteIndex] (h : ∀ s : G, ∃ t, t⁻¹ * s * t ∈ B) : B = ⊤ := by
  have := jordan_finite (B := B.map (QuotientGroup.mk' B.normalCore)) <| by
    rintro ⟨s⟩
    obtain ⟨t, ht⟩ := h s
    exact ⟨t, _, ht, rfl⟩
  rw [← Subgroup.comap_map_eq_self (f := QuotientGroup.mk' B.normalCore) (H := B) (by simpa using B.normalCore_le), this]
  rfl

theorem conj_mem_sup {G : Type*} [Group G] {B U : Subgroup G} [n : U.Normal] {s b k γ t : G} (hb : b ∈ U) (u : (s * b)⁻¹ * k ∈ U)
    (ht : t ∈ U) (m : γ⁻¹ * k * γ ∈ B) : (γ * t⁻¹)⁻¹ * s * (γ * t⁻¹) ∈ B ⊔ U := by
  convert (B ⊔ U).mul_mem ((B ⊔ U).mul_mem ((B ⊔ U).mul_mem (Subgroup.mem_sup_right ht) (Subgroup.mem_sup_left m))
    (Subgroup.mem_sup_right (n.conj_mem' _ (inv_mem (mul_mem hb u)) γ))) (Subgroup.mem_sup_right (inv_mem ht)) using 1
  group

theorem mem_sup_of_ker {G H : Type*} [Group G] [Group H] {B U : Subgroup G} {f : G →* H} (ker : f.ker ≤ B ⊔ U) {k γ t : G}
    (ht : t ∈ U) (hk : k ∈ B) (e : f k = f (t⁻¹ * γ)) : γ ∈ B ⊔ U := by
  simpa using (B ⊔ U).mul_mem (Subgroup.mem_sup_right ht) ((B ⊔ U).mul_mem (Subgroup.mem_sup_left hk)
    (ker (show k⁻¹ * (t⁻¹ * γ) ∈ f.ker by rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel])))

theorem exists_distinct {ι α : Type*} [Finite ι] [Nonempty ι] (p : α → ℕ) {P : ι → α → Prop}
    (h : ∀ i n, ∃ a, n ≤ p a ∧ P i a) (n : ℕ) : ∃ f : ι → α, (p ∘ f).Injective ∧ ∀ i, n < p (f i) ∧ P i (f i) := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  obtain ⟨φ, m, k⟩ := extraction_forall_of_frequently (P := fun j q => ∃ a, p a = q ∧ n < q ∧ P (e.invFun j) a) fun j =>
    frequently_atTop.2 fun m => let ⟨a, l, k⟩ := h (e.invFun j) (m + n + 1); ⟨p a, by omega, a, rfl, by omega, k⟩
  choose f a b c using k
  exact ⟨f ∘ e, fun i j k => he (m.injective (by simpa [a] using k)), fun i =>
    ⟨(b _).trans_eq (a _).symm, by simpa [Function.leftInverse_invFun he i] using c (e i)⟩⟩

variable {ℓ g : ℕ} [Fact ℓ.Prime]

def Sim (c : ℤ_[ℓ]) (s : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : Prop := sᵀ * J (Fin g) ℤ_[ℓ] * s = c • J (Fin g) ℤ_[ℓ]

theorem Sim.mul {c d : ℤ_[ℓ]} {s t : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]} (h : Sim c s) (k : Sim d t) : Sim (c * d) (s * t) := by
  rw [Sim, mul_smul, ← k, ← smul_mul_assoc, ← mul_smul_comm, ← h]
  simp only [transpose_mul, mul_assoc]

theorem sim_one {s : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]} : Sim 1 s ↔ s ∈ symplecticGroup (Fin g) ℤ_[ℓ] := by
  rw [Sim, one_smul, SymplecticGroup.mem_iff']

variable (V : WeightOne ℓ) (g)

def pairs : Subgroup (V.H × (Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ])ˣ) where
  carrier := {γ | Sim (cyc ℓ γ.1) γ.2.1}
  one_mem' := by simp [Sim]
  mul_mem' h k := by simpa using Sim.mul h k
  inv_mem' {γ} h := by
    have := congrArg (fun A => cyc ℓ γ.1⁻¹ • ((γ.2⁻¹).1ᵀ * A * (γ.2⁻¹).1)) h
    simp only [← mul_assoc, ← transpose_mul, Units.mul_inv, transpose_one, one_mul, Units.mul_inv_cancel_right,
      mul_smul_comm, smul_mul_assoc, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at this
    exact this.symm

variable {V g}

def fst : pairs g V →* V.H := (MonoidHom.fst _ _).comp (pairs g V).subtype

def sym : pairs g V →* GalQ := V.H.subtype.comp fst

def mat : pairs g V →* Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ] := (Units.coeHom _).comp ((MonoidHom.snd _ _).comp (pairs g V).subtype)

theorem sym_mem (γ : pairs g V) : sym γ ∈ V.H := (fst γ).2

theorem sim_mat (γ : pairs g V) : Sim (cyc ℓ (sym γ)) (mat γ) := γ.2

theorem continuous_fst' : Continuous (fst : pairs g V → _) := continuous_fst.comp continuous_subtype_val

theorem continuous_sym : Continuous (sym : pairs g V → _) := continuous_subtype_val.comp continuous_fst'

theorem continuous_mat : Continuous (mat : pairs g V → _) :=
  Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)

theorem exists_pair {σ : GalQ} (h : σ ∈ V.H) {s} (k : Sim (cyc ℓ σ) s) : ∃ γ : pairs g V, sym γ = σ ∧ mat γ = s := by
  obtain ⟨u, rfl⟩ : IsUnit s := by
    refine .of_mul_eq_one_right (-cyc ℓ σ⁻¹ • J (Fin g) ℤ_[ℓ] * (sᵀ * J (Fin g) ℤ_[ℓ])) ?_
    rw [mul_assoc, k]
    simp [smul_smul, ← map_mul, J_squared]
  exact ⟨⟨(⟨σ, h⟩, u), k⟩, rfl, rfl⟩

instance : CompactSpace (pairs g V) := by
  have : CompactSpace (Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) := inferInstanceAs (CompactSpace (_ → _ → _))
  have c : Continuous fun γ : V.H × (Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ])ˣ => γ.2.1 := Units.continuous_val.comp continuous_snd
  have d := continuous_cyc (ℓ := ℓ)
  exact isCompact_iff_compactSpace.1 (IsClosed.isCompact (s := {γ : V.H × (Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ])ˣ |
    γ.2.1ᵀ * J (Fin g) ℤ_[ℓ] * γ.2.1 = cyc ℓ γ.1 • J (Fin g) ℤ_[ℓ]}) (isClosed_eq (by fun_prop) (by fun_prop)))

theorem exists_section : ∃ s : V.H → pairs g V, Continuous s ∧ s 1 = 1 ∧ ∀ h, sym (s h) = h := by
  choose s a b using fun h : V.H => exists_pair (g := g) h.2 (s := fromBlocks (cyc ℓ h • 1) 0 0 1) <| by
    simp [Sim, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul]
  have e : IsClosedEmbedding fun γ : pairs g V => (sym γ, mat γ) := (continuous_sym.prodMk continuous_mat).isClosedEmbedding
    fun _ _ h => Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Units.ext (congrArg Prod.snd h)))
  refine ⟨s, e.continuous_iff.2 ?_, e.injective (by simp [a, b]), a⟩
  simp only [Function.comp_def, a, b]
  exact continuous_subtype_val.prodMk (.matrix_fromBlocks (by have := continuous_cyc (ℓ := ℓ); fun_prop)
    continuous_const continuous_const continuous_const)

theorem exists_level {U : Set (pairs g V)} (h : U ∈ 𝓝 1) :
    ∃ N ∈ 𝓝 (1 : GalQ), ∃ j, ∀ γ, sym γ ∈ N → mat γ - 1 ∈ mults ℤ_[ℓ] _ j → γ ∈ U := by
  have e : IsClosedEmbedding fun γ : pairs g V => (sym γ, mat γ) := (continuous_sym.prodMk continuous_mat).isClosedEmbedding
    fun _ _ h => Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Units.ext (congrArg Prod.snd h)))
  rw [e.nhds_eq_comap, map_one, map_one] at h
  obtain ⟨⟨N, j⟩, ⟨n, -⟩, k⟩ := (((𝓝 (1 : GalQ)).basis_sets.prod_nhds (basis_mults 1)).comap _).mem_iff.1 h
  exact ⟨N, n, j, fun γ a b => k ⟨a, b⟩⟩

variable {X : Family ℓ g} (B : X.Basic) {x y : Fin X.m → Qbar}

variable (V) in
def image (hx : X.IsPointOfBase x) : Subgroup (pairs g V) where
  carrier := {k | sym k ∈ MulAction.stabilizer GalQ x ∧ X.gal (sym k) x = mat k}
  one_mem' := ⟨by simp, by simp [B.gal_one hx]⟩
  mul_mem' {a b} h k := ⟨mul_mem (a := sym a) (b := sym b) h.1 k.1, by
    rw [map_mul, map_mul, B.gal_mul hx, show sym b ∘ x = x from k.1, h.2, k.2]⟩
  inv_mem' {a} h := ⟨inv_mem (x := sym a) h.1, by
    have := B.gal_inv_mul hx (sym a)
    rw [show sym a ∘ x = x from h.1, h.2] at this
    exact left_inv_eq_right_inv this (by simp [← map_mul])⟩

theorem exists_image (hx : X.IsPointOfBase x) {σ : GalQ} (h : σ ∈ V.H) (e : σ ∘ x = x) : ∃ k ∈ image V B hx, sym k = σ := by
  obtain ⟨k, rfl, m⟩ := exists_pair h (B.gal_pairing σ hx)
  exact ⟨k, ⟨e, m.symm⟩, rfl⟩

theorem conj_image (hx : X.IsPointOfBase x) (hy : X.IsPointOfBase y) {v : AlgebraicPrime} {τ : GalQ} (hτ : τ ∈ V.H) (hp : X.p₀ ≤ v.p)
    (near : Near v.abs (τ ∘ x) y) {k} (hk : k ∈ image V B hy) (f : v.IsFrob (sym k)) (e : sym k ∘ τ ∘ x = τ ∘ x) :
    ∃ γ, sym γ = τ ∧ γ⁻¹ * k * γ ∈ image V B hx := by
  have hv := v.isPrimeOver f.1
  obtain ⟨γ, rfl, m⟩ := exists_pair (V := V) hτ (s := X.red v.abs (τ ∘ x) y * X.gal τ x) <| by
    simpa using (sim_one.2 (B.red_pairing hv hp (hx.gal τ) hy near)).mul (d := cyc ℓ τ) (B.gal_pairing τ hx)
  have fix : sym (γ⁻¹ * k * γ) ∘ x = x := funext fun i => (sym γ).symm_apply_eq.2 (congrFun e i)
  refine ⟨γ, rfl, fix, ((Group.isUnit γ).map mat).mul_left_cancel ?_⟩
  have a := B.gal_mul hx (sym γ) (sym (γ⁻¹ * k * γ))
  have r := B.red_gal hv hv f.abs_apply hp (hx.gal _) hy near
  have c : γ * (γ⁻¹ * k * γ) = k * γ := by group
  rw [fix, ← map_mul, c, map_mul, B.gal_mul hx] at a
  rw [e, show sym k ∘ y = y from hk.1, hk.2] at r
  rw [← map_mul, c, map_mul mat, m, mul_assoc, ← a, ← mul_assoc, r, mul_assoc]

theorem rational_of_fixed {v : AlgebraicPrime} {σ : GalQ} (hx : X.IsPointOfBase x) (i : ∀ k, v.abs (x k) ≤ 1) (f : v.IsFrob σ) (e : σ ∘ x = x) :
    Rational X.base v x := by
  choose n hn using fun k => exists_int_near f (congrFun e k) (i k)
  exact ⟨f.1, hx, n, fun k => ⟨i k, hn k⟩⟩

set_option maxHeartbeats 600000 in
variable (V) in
include B in
theorem exists_point [Chebotarev] (ap : Approximation) (Ar : X.Arithmetic) : ∃ b, ∀ v₁ y₁, b ≤ v₁.p → Rational X.base v₁ y₁ →
    ∀ (U : Subgroup (pairs g V)) [U.Normal], IsOpen (U : Set (pairs g V)) → ∃ C : ℕ, ∀ v y, C ≤ v.p → Rational X.base v y →
    ∃ A : Point V X, A.G.index ≤ C ∧ height A.x ≤ C * Real.log v.p ∧ Galois.logSum A.S ≤ C * Real.log v.p ∧
      image V A.basic A.on ⊔ U = ⊤ ∧ (v.p ∉ A.S ∧ Near v.abs A.x y ∧ ∀ σ, v.IsFrob σ → σ ∘ A.x = A.x) ∧
      v₁.p ∉ A.S ∧ ∃ τ ∈ V.H, Near v₁.abs (τ ∘ A.x) y₁ ∧ ∀ σ, v₁.IsFrob σ → σ ∘ τ ∘ A.x = τ ∘ A.x := by
  obtain ⟨b, ap⟩ := ap X.m X.base B.smooth B.irreducible
  let n := X.p₀ + V.p₀ + 4
  refine ⟨b + n, fun v₁ y₁ le r₁ U _ o => ?_⟩
  obtain ⟨sec, cs, s1, hs⟩ := exists_section (V := V) (g := g)
  obtain ⟨N₀, hN₀, j, lev⟩ := exists_level (o.mem_nhds U.one_mem)
  obtain ⟨N, nN, oN, hN⟩ := exists_subgroup (inter_mem hN₀
    ((V.isOpen.isOpenMap_subtype_val _ (o.preimage cs)).mem_nhds ⟨1, by simp [s1], rfl⟩))
  have lift {τ} (h : τ ∈ N) : ∃ u ∈ U, sym u = τ := let ⟨t, m, e⟩ := (hN h).2; ⟨_, m, (hs t).trans e⟩
  have NH {τ} (h : τ ∈ N) : τ ∈ V.H := let ⟨u, _, e⟩ := lift h; e ▸ sym_mem u
  let K : Subgroup (pairs g V) := sym.ker
  have := U.quotient_finite_of_isOpen o
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨w, inj, hw⟩ := exists_distinct (fun a : AlgebraicPrime × (Fin X.m → Qbar) => a.1.p) (P := fun (s : K ⧸ U.subgroupOf K) a =>
      ∃ r : Rational X.base a.1 a.2, ∃ k ∈ image V B r.on, a.1.IsFrob (sym k) ∧ s.out.1⁻¹ * k ∈ U) (fun s m => by
    obtain ⟨s, ks⟩ := s.out
    obtain ⟨L, _, rfl⟩ := Galois.exists_fixingSubgroup oN
    obtain ⟨z, hz, -, big⟩ := Ar.monodromy L j (f := 1) fun h => B.irreducible.one_notMem (by simpa using Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap ℚ Qbar)) h)
    obtain ⟨σ, hσ, e, c, hc⟩ := big (mat s) (sim_one.1 (by simpa [show sym s = 1 from ks] using sim_mat s))
    obtain ⟨m', int⟩ := eventually_atTop.1 (eventually_all.2 fun k => eventually_integral (z k))
    obtain ⟨v, τ, l, f, ⟨hτ, fix⟩, cl⟩ := exists_frob (inter_mem ((oN.inter (isOpen_stabilizer z)).mem_nhds ⟨hσ, e⟩)
      ((B.continuous_gal hz).tendsto σ ((basis_mults _).mem_of_mem (i := j) trivial))) (m + m')
    obtain ⟨k, hk, rfl⟩ := exists_image B hz (NH hτ) fix
    refine ⟨(v, z), le_of_add_le_left l, rational_of_fixed hz (fun k => int _ (le_of_add_le_right l) k v rfl) f fix, k, hk, f,
      lev _ (by simpa [show sym s = 1 from ks] using (hN hτ).1) ?_⟩
    obtain ⟨d, hd⟩ := mem_mults_iff.1 cl
    change X.gal _ z - _ = _ at hd
    rw [hk.2, hc, sub_eq_iff_eq_add] at hd
    refine mem_mults_iff.2 ⟨mat s⁻¹ * (c + d), ?_⟩
    rw [map_mul, hd, mul_add, mul_add, ← map_mul, inv_mul_cancel, map_one]
    simp only [mul_smul_comm, mul_add, smul_add]
    abel) v₁.p
  obtain ⟨C, hC⟩ := ap (Option (K ⧸ U.subgroupOf K)) (·.elim v₁ fun s => (w s).1) (·.elim y₁ fun s => (w s).2) N oN
    (by
      rintro (_ | s) (_ | t) e
      exacts [rfl, ((hw t).1.ne e).elim, ((hw s).1.ne' e).elim, congrArg _ (inj e)])
    (by
      rintro (_ | s)
      exacts [⟨le_of_add_le_left le, r₁⟩, ⟨(le_of_add_le_left le).trans (hw s).1.le, (hw s).2.1⟩])
  obtain ⟨D, hD⟩ := exists_nat_ge (Galois.logSum (.range n))
  refine ⟨C + D + (V.H.index * C + n), fun v y l r => ?_⟩
  obtain ⟨x, S, hx, idx, ht, sum, int, unr, disj, at_v, at_w⟩ := hC v y (by omega) r
  have log : 1 ≤ Real.log v.p := (Real.le_log_iff_exp_le (mod_cast r.prime.pos)).2
    (Real.exp_one_lt_three.le.trans (mod_cast (by omega : 3 ≤ v.p)))
  have pos : (0 : ℝ) ≤ (V.H.index * C + n : ℕ) * Real.log v.p := by positivity
  have posD : (D : ℝ) ≤ D * Real.log v.p := le_mul_of_one_le_right D.cast_nonneg log
  refine ⟨⟨B, x, hx, S ∪ .range n, fun h => by simp at h; omega, fun u p h => int u p (by simp_all),
    unr.mono Finset.subset_union_left le_rfl⟩, ?_, ?_, ?_, ?_, ⟨by simp [at_v.1]; omega, at_v.2⟩,
    by have := (at_w none).1; simp at this ⊢; exact ⟨this, by omega⟩, ?_⟩
  · exact Subgroup.index_inf_le.trans ((Nat.mul_le_mul_left _ idx).trans (by omega))
  · rw [Nat.cast_add, Nat.cast_add C]; linarith [D.cast_nonneg (α := ℝ)]
  · have : Galois.logSum (S ∪ .range n) + Galois.logSum (S ∩ .range n) = Galois.logSum S + Galois.logSum (.range n) :=
      Finset.sum_union_inter
    rw [Nat.cast_add, Nat.cast_add C]; linarith [Galois.logSum_nonneg (S ∩ .range n)]
  · let Im := image V B hx ⊔ U
    have : Im.FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
    have ker : K ≤ Im := Subgroup.subgroupOf_eq_top.1 <| jordan fun s => by
      obtain ⟨lt, r, k, hk, f, u⟩ := hw s
      obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf K) s
      obtain ⟨-, τ', near, fix⟩ := at_w (some s)
      obtain ⟨τ, hτ, e⟩ := disj τ'
      rw [← e] at near fix
      obtain ⟨γ, rfl, m⟩ := conj_image B hx r.on (NH hτ) (by change _ ≤ (w s).1.p; omega) near hk f (fix _ f)
      obtain ⟨t, ht, et⟩ := lift hτ
      refine ⟨⟨γ * t⁻¹, by simp [K, et]⟩, ?_⟩
      rw [hb] at u
      exact conj_mem_sup (s := s.1) (b := b.1.1) b.2 u ht m
    refine eq_top_iff.2 fun γ _ => ?_
    obtain ⟨τ, hτ, e⟩ := disj (sym γ)
    obtain ⟨t, ht, rfl⟩ := lift hτ
    obtain ⟨k, hk, ek⟩ := exists_image B hx (sym_mem (t⁻¹ * γ)) (funext fun i => (sym t).symm_apply_eq.2 (congrFun e i).symm)
    exact mem_sup_of_ker ker ht hk ek
  · obtain ⟨-, τ', near⟩ := at_w none
    obtain ⟨τ, hτ, e⟩ := disj τ'
    exact ⟨τ, NH hτ, e ▸ near⟩

end ShtukaTheory.Abelian.Reference
