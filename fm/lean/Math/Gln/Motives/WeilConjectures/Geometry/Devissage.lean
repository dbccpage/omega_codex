import Gln.Motives.WeilConjectures.Geometry.Jouanolou
import Gln.Motives.WeilConjectures.ExponentialSums.StationaryPhase

open AlgebraicGeometry CategoryTheory MvPolynomial Set Sum

universe u
namespace Weil.Model
variable {k : Type u} [CommRing k] {Y : Over (Spec (.of k))} {d : ℕ} (𝓜 : Model Y d)

noncomputable abbrev stratum (c : Fin 𝓜.N) := Sum.elim (𝓜.U c).P.relation
  fun i : Σ e : Iio c, Fin (𝓜.overlap e c).n ↦ (𝓜.U c).P.σ ((𝓜.overlap i.1 c).s i.2)

noncomputable instance : System 𝓜.variety := by
  choose _ _ _ hf using 𝓜.exists_equations
  exact hf ▸ inferInstance

noncomputable instance (c) : System (𝓜.pairs c) := by
  choose _ _ _ _ linear using 𝓜.linear c
  exact linear ▸ inferInstance

section
variable {G : Type} [CommGroup G] {δ 𝕃 : G} (𝓗 : Rules k δ 𝕃) (a : Line) (c : Fin 𝓜.N)

theorem Hc_pairs {Z} [System Z] (hZ : Z ⊆ zeros (𝓜.U c).P.relation) :
    𝓗.Hc 0 (times Z disc ∩ 𝓜.pairs c) = 𝓗.Hc 0 Z := by
  obtain ⟨_, _, c₀, M, eq⟩ := 𝓜.linear c
  refine eq ▸ 𝓗.fibres 𝔻 0 Z c₀ M (fun w hw ↦ ?_) inter_subset_left
  obtain ⟨φ, hφ⟩ := (𝓜.U c).P.forall_aeval_relation.1 (mem_zeros.1 (hZ hw))
  obtain ⟨e, ψ, integral, hψ⟩ := 𝓜.integral w ((𝓜.U c).π.map φ)
  obtain ⟨b, slice⟩ := 𝓜.slice e
  exact ⟨ψ ∘ b, ⟨hw, fun _ ↦ integral _⟩, eq.ge ⟨φ, hφ, hψ ▸ slice ψ⟩⟩

theorem _root_.Weil.Line.exists_centre {σ : Type} {x : Point k σ} (hx : x ∈ a.space) :
    ∃ y : Point k σ, ∀ f : MvPolynomial σ k,
      aeval y.val f = 0 ↔ aeval x.val f ∈ (a.ring x).nonunits := by
  let v := (aeval x.val).toRingHom.codRestrict _ (a.aeval_mem hx)
  let 𝔭 := (IsLocalRing.maximalIdeal _).comap v
  refine ⟨⟨⊤, by simp, algebraMap (MvPolynomial σ k) 𝔭.ResidueField ∘ X⟩, fun f ↦ ?_⟩
  simpa [aeval_algebraMap_apply] using! (a.ring x).valuation_lt_one_iff (v f)

variable {𝓜 c} in
theorem null_frame {y : Point k _} (hy : y ∈ 𝓜.pairs c ∩ a.space) :
    y.proj inr ∉ a.null (𝓜.frame c none) ∧ (y.proj inl ∈ a.null (𝓜.stratum c ∘ inr) ↔
      ∀ e < c, y.proj inr ∈ a.null (𝓜.frame e none)) := by
  obtain ⟨y', centre⟩ := a.exists_centre hy.2
  obtain ⟨_, _, _, _, eq⟩ := 𝓜.linear c
  obtain ⟨φ, hφ, lies⟩ : y' ∈ 𝓜.pairs c := eq.le (by simp [↓centre, ↓mem_zeros.1 (eq.ge hy.1)])
  have null {τ ρ : Type} (e : τ → _) (h : ρ → _) : y.proj e ∈ a.null h ↔ y'.proj e ∈ zeros h := by
    simp [↓mem_zeros, Line.null, ← aeval_rename, centre]
  have list e : y.proj inr ∈ a.null (𝓜.frame e none) ↔ ∀ ψ, (𝓜.U e).π.map ψ ≠ (𝓜.U c).π.map φ :=
    (null ..).trans (mem_zeros_frame e _ lies)
  refine ⟨by simp [list], (null ..).trans ?_⟩
  simp [list, ← hφ, Sigma.forall, Overlap.forall_eq_zero]

variable {𝓜 c} in
theorem localisation {S} [System S] (hV : S ⊆ 𝓜.variety) (hS : S ⊆ a.space) :
    Triangle (a.pick δ δ⁻¹) (𝓗.Hc 0 (times a.space S ∩ 𝓜.pairs c)) (𝓗.Hc 0 S)
      (𝓗.Hc 0 (S ∩ a.null (𝓜.frame c none))) := by
  convert 𝓗.rabinowitsch a S _ hS
  set P := times a.space S ∩ 𝓜.pairs c
  have hP : P ⊆ a.space := fun _ hy ↦ Sum.rec hy.1.1 (hS hy.1.2)
  have empty : 𝓗.Hc 0 (P ∩ a.null (rename inr ∘ 𝓜.frame c none)) = 0 := 𝓗.Hc_empty
    fun y ⟨hy, null⟩ ↦
      (null_frame a ⟨hy.2, hP hy⟩).1 (by simpa [Line.null, aeval_rename] using null)
  rw [(𝓗.rabinowitsch a P _ hP).symm.eq_right empty]
  let v := lagrange 0 ∘ 𝓜.frame c ∘ some
  refine congrArg _ <|
    𝓗.isomorphism _ (Sum.elim (Sum.elim v (X ∘ inl)) (X ∘ inr)) (X ∘ Sum.map inr id) ?_ ?_
  ·
    intro y ⟨⟨hz, hw⟩, one⟩
    obtain ⟨x, lies⟩ := hV hz
    obtain ⟨φ, rfl⟩ : ∃ φ, (𝓜.U c).π.map φ = x := by
      by_contra! outside
      simp [mem_zeros.1 ((mem_zeros_frame c (y.proj inl) lies).2 outside)] at one
    have integral i : aeval y.val (v i) ∈ a.ring y := a.aeval_mem (Sum.rec (hS hz) hw) _
    have pair : { y with val := Sum.elim (aeval y.val ∘ v) (y.val ∘ inl) } ∈ P :=
      ⟨⟨integral, hz⟩, φ, val_eq c y lies one, lies⟩
    simpa [↓comp_elim, Function.comp_def, aeval_rename] using! ⟨⟨pair, hw⟩, by simpa using! one⟩
  ·
    intro y ⟨⟨⟨⟨_, hz⟩, φ, hφ, lies⟩, hw⟩, one⟩
    let y' := y.proj (Sum.map inr id)
    have mem : y' ∈ times S a.space ∩ zeros ![lagrange (-1) (𝓜.frame c none)] :=
      ⟨⟨hz, hw⟩, by simpa [aeval_rename] using! one⟩
    have eq : y.val ∘ inl ∘ inl = aeval y'.val ∘ v := hφ.symm.trans (val_eq c y' lies mem.2)
    simp only [Function.comp_def, aeval_X]
    exact ⟨mem, by simpa using! congrFun eq⟩

theorem devissage :
    ∃ b, ∑ c, 𝓗.Hc 0 (a.space ∩ zeros (𝓜.U c).P.relation ∩ a.null (𝓜.stratum c ∘ inr)) =
      𝓗.Hc 0 (disc ∩ 𝓜.variety) + (b + a.pick δ δ⁻¹ • b) := by
  have inside {σ} : (disc : Set (Point k σ)) ⊆ a.space := by cases a <;> simp
  refine 𝓗.exists_sum_eq 0 _ (fun c ↦ a.null (𝓜.frame c none)) (fun z ⟨integral, x, lies⟩ ↦ ?_)
    fun c T _ eq ↦ ?_
  ·
    obtain ⟨c, ψ, le, rfl⟩ := 𝓜.integral z x
    exact ⟨c, (null_frame a (y := { z with val := Sum.elim _ z.val })
      ⟨⟨ψ, rfl, lies⟩, inside (Sum.rec (fun _ ↦ le _) integral)⟩).1⟩
  rw [← 𝓜.Hc_pairs 𝓗 c (by grind)]
  convert localisation 𝓗 a (S := T) (by grind) (by grind) using 2
  refine Set.ext fun y ↦ and_congr_left fun pair@⟨φ, hφ, lies⟩ ↦ ?_
  have chart : y ∈ times (zeros (𝓜.U c).P.relation) 𝓜.variety :=
    ⟨mem_zeros.2 ((𝓜.U c).P.forall_aeval_relation.2 ⟨φ, hφ⟩), _, lies⟩
  have same (hv : y.proj inl ∈ a.space) (hz : y.proj inr ∈ disc) :
      y.proj inl ∈ a.null (𝓜.stratum c ∘ inr) ↔ ∀ e < c, y.proj inr ∈ a.null (𝓜.frame e none) :=
    (null_frame a ⟨pair, Sum.rec hv (inside hz)⟩).2
  grind

end

theorem sum_card_stratum (E : Type u) [Field E] [Algebra k E] [Finite E] :
    ∑ c, {w : _ → E | ∀ i, aeval w (𝓜.stratum c i) = 0}.ncard = Nat.card (Points Y E) := by
  let D := disjointed fun c ↦ range ((𝓜.U c).π.map (E := E))
  have cover : ⋃ c, D c = univ := iUnion_disjointed.trans <| iUnion_eq_univ_iff.2 𝓜.cover
  rw [← ncard_univ, ← cover, ncard, encard_iUnion_of_finite (disjoint_disjointed _),
    finsum_eq_sum_of_fintype, ← ENat.toNat_natCast (∑ _, _), Nat.cast_sum]
  congr! with c
  trans ((𝓜.U c).π.map ⁻¹' D c).encard
  ·
    rw [(toFinite _).cast_ncard_eq, ← (𝓜.U c).P.comp_val_injective.encard_image]
    congr with w
    simp only [Sum.forall (α := _ ⊕ _), Sum.elim_inl, (𝓜.U c).P.forall_aeval_relation,
      ← exists_and_right]
    refine exists_congr fun φ ↦ and_comm.trans (and_congr_left ?_)
    rintro rfl
    simp [D, disjointed_eq_inter_compl, Sigma.forall, Overlap.forall_eq_zero]
  ·
    exact encard_preimage_of_injective_subset_range (𝓜.U c).π.map_injective (disjointed_subset _ c)

variable {F : Type u} [Field F] [Finite F] [Algebra k F] {𝓗 𝓗' : Rules k 𝕋 (lefschetz ℂ F)}
  (h𝓗 : 𝓗.Frobenius 𝓗')
include h𝓗

theorem _root_.Weil.Chart.duality (U : Chart Y d) {ρ} [Finite ρ] (w : ρ → _) :
    𝓗.Hc 0 (zeros (Sum.elim U.P.relation w)) =
      𝓗'.Hc 0 (disc ∩ zeros U.P.relation ∩ tube w) ∘ (lefschetz ℂ F ^ d / ·) := by
  ext
  simp [h𝓗.duality, 𝓗'.gysin, pow_add, mul_div_assoc]

theorem counts (weights : ∀ c, ∃ A, 𝓗.Hc 0 (zeros (𝓜.stratum c)) = .of A ∧
      ∀ x ∈ A, relativeSize F x ≤ 1) :
    ∃ M, 𝓗.Hc 0 (disc ∩ 𝓜.variety) = .of M ∧ (∀ x ∈ M, relativeSize F x = 1) ∧
      M = M.map (lefschetz ℂ F ^ d / ·) ∧
      ∀ (E : Type u) [Field E] [Algebra F E] [Algebra k E] [IsScalarTower k F E] [Finite E],
        tr M (Module.finrank F E) = Nat.card (Points Y E) := by
  choose A hA bound using weights
  replace bound : ∀ x ∈ ∑ c, A c, relativeSize F x ≤ 1 := by grind [Multiset.mem_sum]
  obtain ⟨M, le, hM, tr_eq⟩ :
      ∃ M ≤ ∑ c, A c, 𝓗.Hc 0 (disc ∩ 𝓜.variety) = .of M ∧ tr M = tr (∑ c, A c) :=
    exists_tr_eq (by simpa [← hA, ↓𝓗.gysin] using 𝓜.devissage 𝓗 𝔸)
  let dual := Equiv.divLeft (lefschetz ℂ F ^ d)
  obtain ⟨b, pairs⟩ := 𝓜.devissage 𝓗' 𝔻
  have dual_pairs : Mult.of (∑ c, A c) =
      𝓗'.Hc 0 (disc ∩ 𝓜.variety) ∘ dual + (b ∘ dual + (𝕋 : _ × ℂˣ) • b ∘ dual) := by
    simpa [← hA, Chart.duality h𝓗, dual, div_eq_inv_mul, mul_assoc, mul_left_comm,
      _root_.funext_iff] using congr($pairs ∘ dual)
  obtain ⟨D, le', hD, tr_dual⟩ := exists_tr_eq ⟨_, dual_pairs⟩
  obtain rfl : M.map dual = D := by
    rw [← Mult.of_inj, ← hD, Mult.of_map, ← hM, h𝓗.agree (by simp [hM, _root_.funext_iff])
      fun top ↦ by simp [top, _root_.funext_iff] at hD]
    ext
    simp [dual, div_eq_inv_mul]
  have pure x (hx : x ∈ M) : relativeSize F x = 1 := pure_of_le (bound x (Multiset.mem_of_le le hx))
    (bound _ (Multiset.mem_of_le le' (M.mem_map_of_mem _ hx)))
  have pure_dual : ∀ x ∈ M.map dual, relativeSize F x = 1 :=
    Multiset.forall_mem_map_iff.2 (by simp +contextual [dual, pure])
  have self_dual : M = M.map dual := eq_of_pure pure pure_dual (by simp [tr_eq, tr_dual])
  refine ⟨M, hM, pure, self_dual, fun E _ _ _ _ _ ↦ ?_⟩
  cases nonempty_fintype E
  obtain ⟨χ, -, trace⟩ := h𝓗.trace E
  simp [tr_eq, trace (hA _), ← 𝓜.sum_card_stratum, ← ncard_coe_finset]

end Weil.Model
