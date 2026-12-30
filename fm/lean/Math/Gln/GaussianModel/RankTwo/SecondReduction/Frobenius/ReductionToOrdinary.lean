import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.DerivativeOnLine

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Legs.Exact Polynomial
open scoped Kronecker

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L}

theorem excess_image_of_idempotent {f : Ω.Map Unit Unit} {A} {X Y : Ω.Sub Unit} (h : (On A).HasMap f) (idem : f * f = f) (x : On Aᶜ X) (y : On Aᶜ Y) :
    exc (f.image X) (f.image Y) = rk f.range * exc X Y := by
  have r {X : Ω.Sub Unit} (x : On Aᶜ X) : rk (f.image X) = rk f.range * rk X := by
    have o : On A f.range := h.image (Class.top _)
    rw [← Indep.rk_inf (by sites)]; congr 1; ext v
    simp only [Lin.Sub.mem_inf, Lin.Map.mem_image]
    exact ⟨fun ⟨u, m, e⟩ => ⟨⟨u, trivial, e⟩, e ▸ mem_of_on h x m⟩, fun ⟨⟨u, _, e⟩, m⟩ => ⟨v, m, e ▸ congrArg (· u) idem⟩⟩
  rw [exc, ← Lin.Map.image_sup, r (Class.sup _ x y), r y, exc, mul_sub]

theorem Band.lift_eq_zero (B : Band) {α : Type} [Fintype α] [DecidableEq α] {q d k r s : ℕ} {a : Fld} (le : r ≤ d)
    (h : ∀ i < B.n, ∀ v j' j l' l, X ^ r ∣ B.res q i ((X - C (X ^ q)) ^ s * X ^ v) j' j l' l) {F : Matrix α α Fld[X][X]} (dvd : ∀ u v, (X - C (X ^ q)) ^ s ∣ F u v) :
    B.lift (room (q * B.e) d k r a a) F = 0 := by
  choose G e using dvd
  rw [show F = Matrix.diagonal (fun _ : α => (X - C (X ^ q) : Fld[X][X]) ^ s) * Matrix.of G from Matrix.ext fun _ _ => (e ..).trans (by simp), map_mul]
  refine mul_eq_zero_of_left (Matrix.ext fun u v => ?_) _
  rw [lift_apply, Matrix.diagonal_apply]; split; swap; · simp
  have z {R : Room (q * B.e) d} {A : B.Coef q Fld[X]} (h : ∀ x y, R.f ∣ taylor (-R.b) (A x y)) : R.hom A = 0 := by
    rw [R.hom_apply, show blow R.line A = 0 by ext; simp [Room.line, mulMod_of_dvd R.monic (h ..)]]; simp [spread]
  rw [z fun x y => ?_]; · rfl
  obtain ⟨g, e⟩ := h _ u.1.1.2.2 v.1.1.2 u.1.2 v.1.2 x y
  rw [room_f le, root_apply, e]; simp [sub_eq_add_neg]

namespace Setting
variable (S : Setting Ω W)

abbrev plainTensorFactor : S.Plain fun i => Fin (S.Mc i) × Fin (S.Mz i) :=
  ⟨(Factor.of S.C).tens (.of S.Z) (Factor.disjoint_of S.disjoint.2.1), (Finset.coe_union ..).trans_le (Set.union_subset S.plainC.le S.plainZ.le)⟩

theorem exists_gives_shift {c : τ → ℕ} (l : ∀ i, c i ≤ S.Mz i) {g} (h : ∀ j, g ∈ intPolys (S.q j)) :
    ∃ f, S.Gives f (fun _ => S.plainTensorFactor.1) fun _ i => shiftMatrix _ _ (X ^ c i) g :=
  Huge.exists_gives _ (fun _ => by simpa using admissible_shift (Q := S.Mc) Width.Linear.short Width.Linear.short 0 g l)
    (.of_forall fun j => .of_forall fun _ _ _ => Integral.mulMod (monic_X_pow _) (pow_mem X_mem _) (subst_mem (h j) ..) _ _)

theorem gives_blur : S.Gives S.blur (fun _ => S.plainTensorFactor.1) fun _ i => shiftMatrix _ _ (X ^ S.Mz i) X := by
  obtain ⟨f, h⟩ := S.exists_gives_shift (fun _ => le_rfl) fun _ => X_mem
  rwa [blur, shift, dite_eq_left (Finset.disjoint_coe.1 S.disjoint.2.1), Huge.HasValue.value_eq (g := f) (by simpa only [Factor.tens_chart, Factor.of_chart] using h.2)]

theorem hasValue_blur : S.HasValue (fun _ => shift S.C S.Z (fun i => X ^ S.Mz i) X) S.blur := by
  rw [shift, dite_eq_left (Finset.disjoint_coe.1 S.disjoint.2.1)]; simpa only [Factor.tens_chart, Factor.of_chart] using S.gives_blur.2

abbrev half := S.jet (fun _ => S.Z) 0 (1 / 2)

theorem gives_half : S.Gives S.half (fun _ => S.plainTensorFactor.1) fun _ i => 1 ⊗ₖ cut _ (S.Mz.len (1 / 2) i) :=
  ((S.gives_jet (fun _ => S.Z) 0 _).congr fun _ => .of_forall fun _ => centre_zero _).right (d := fun _ => Factor.disjoint_of S.disjoint.2.1)

namespace Rig
variable {S} (G : S.Rig) (a : Fld)

theorem gives_left : S.Gives (G.shift S.plainC a a S.ε S.zeta) (fun j => G.whole S.plainTensorFactor (S.n j) j)
    fun j i => (thinBandParameters S.M (S.n j) i).lift (S.room (S.n j) a a S.ε j i) (subst _ (S.zeta j) ⊗ₖ 1) :=
  ((G.gives_shift S.plainC S.ε_mem a a .zeta).left (G := fun _ => .of S.Z) (d := fun _ => G.whole_disjoint S.plainC _ _ S.plainZ S.disjoint.2.1)).reindex
    (fun _ _ u => ((((u.1.1.1.1, u.1.1.2), u.1.2), u.2), u.1.1.1.2)) (fun _ _ u => ⟨((((u.1.1.1.1, u.2), u.1.1.1.2), u.1.1.2), u.1.2), rfl⟩)
    (by simp; grind) (by intros; simp only [Factor.tens_chart, joins_tens]; tauto)
    fun _ _ u v => by by_cases u.1.1.1.2 = v.1.1.1.2 <;> simp [Band.lift_apply, Matrix.one_apply, *]

theorem gives_right : S.Gives (G.shift S.plainZ a a S.ε S.zeta) (fun j => G.whole S.plainTensorFactor (S.n j) j)
    fun j i => (thinBandParameters S.M (S.n j) i).lift (S.room (S.n j) a a S.ε j i) (1 ⊗ₖ subst _ (S.zeta j)) :=
  ((G.gives_shift S.plainZ S.ε_mem a a .zeta).left (G := fun _ => .of S.C) (d := fun _ => G.whole_disjoint S.plainZ _ _ S.plainC S.disjoint.2.1.symm)).reindex
    (fun _ _ u => ((((u.1.1.1.2, u.1.1.2), u.1.2), u.2), u.1.1.1.1)) (fun _ _ u => ⟨((((u.2, u.1.1.1.1), u.1.1.1.2), u.1.1.2), u.1.2), rfl⟩)
    (by simp; grind) (by intros; simp only [Factor.tens_chart, joins_tens]; tauto)
    fun _ _ u v => by by_cases u.1.1.1.1 = v.1.1.1.1 <;> simp [Band.lift_apply, Matrix.one_apply, *]

theorem half_shift_blur : S.half * S.jetQ a S.ε * G.shift S.plainZ a a S.ε S.zeta * (S.blur * S.jetQ a S.ε) =
    S.half * S.jetQ a S.ε * (S.blur * S.jetQ a S.ε) * (G.shift S.plainC a a S.ε S.zeta * G.shift S.plainZ a a S.ε S.zeta) := by
  have c := G.gives_left a; have z := G.gives_right a
  have h := G.gives_const S.ε_mem S.plainTensorFactor a a S.gives_half
  have b := G.gives_const S.ε_mem S.plainTensorFactor a a S.gives_blur
  refine ((h.mul z).mul b).unique ((h.mul b).mul (c.mul z)) ?_
  filter_upwards [S.eventually_κ (fun κ => S.ε - (1 - 2 * κ) * (1 / 2 * S.ζ - κ * 2)) (c := 0) (by linarith [S.lt_ζ])] with j lt
  have r := ((((S.Mz.ratio_floor (t := 1 / 2) (by norm_num)).mul S.ratio_z).sub_const (S.κ j * 2)).const_mul (1 - 2 * S.κ j)).eventually_const_lt (sub_neg.1 lt)
  filter_upwards [r, thin S.M (S.n j), S.level j] with i r t e
  simp only [← map_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul]; rw [← sub_eq_zero, ← map_sub]
  refine Band.lift_eq_zero _ (s := S.Mz.len (1 / 2) i) (len_le (S.ε_le.trans (by norm_num)) _) (fun _ l _ => t.dvd ?_ l) fun u v => ?_
  · have := S.ε_pos; have := S.M.cast_pos i; have := S.Mz.cast_pos i
    have : 0 ≤ 1 - 2 * S.κ j := by grw [κ, ← t.big]; norm_num
    grw [← κ, t.cast_n_le, ← κ, Width.len, Nat.floor_le (by positivity), r, e, ← Width.len]; push_cast; exact le_of_eq (by field_simp)
  exact dvd_cut_subst_shift (pow_dvd_pow_of_dvd (dvd_smul_of_dvd (S.t j)⁻¹ dvd_rfl) _) (by rify; grw [Width.len, Nat.floor_le (by positivity)]; linarith) _ u v

theorem excess_shift_image_le {K : Ω.Sub Unit} (on : On (S.C.sites ∪ S.sources) K) :
    exc ((G.shift S.plainC a a S.ε S.zeta).image K) K ≤ 2 * S.ε * dist (S.blur.image K) K := by
  obtain ⟨_, _, _, _⟩ := S.disjoint; have := G.apart
  have ζ := Variable.zeta (S := S)
  have oB : (On (S.C.sites ∪ S.Z.sites)).HasMap S.blur := S.gives_blur.on fun _ => (Finset.coe_union ..).le
  have oH : (On S.Z.sites).HasMap S.half := (S.gives_jet ..).on fun _ => subset_rfl
  have oC : (On (S.C.sites ∪ G.sites ∪ S.lines)).HasMap _ := G.on_shift S.plainC S.ε_mem a a ζ
  have oJ := S.on_jetQ a S.ε
  have keep {ξ} (h : S.Variable ξ) {x} (m : x ∈ K) := mem_of_on (A := S.Z.sites ∪ G.sites ∪ S.lines) (G.on_shift S.plainZ S.ε_mem a a h) (by sites) m
  have BJ : S.blur * S.jetQ a S.ε = S.jetQ a S.ε * S.blur := Lin.Map.ext (commute_of_on oJ oB (by sites))
  have JJ : S.jetQ a S.ε * S.jetQ a S.ε = S.jetQ a S.ε := by simp [Huge.jet_mul_jet]
  have im (f g : Ω.Map Unit Unit) (X) : (f * g).image X = f.image (g.image X) := Lin.Map.image_comp ..
  have ZK : (G.shift S.plainZ a a S.ε S.zeta).image K = (S.jetQ a S.ε).image K := by
    apply le_antisymm
    · rw [← G.jet_shift _ S.ε_mem ζ, im]; exact Lin.Map.image_mono _ (Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (keep ζ m))
    · rw [← G.shift_cancel S.plainZ (b := a) S.ε_mem ζ ζ.neg (by simp), im]
      exact Lin.Map.image_mono _ (Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (keep ζ.neg m))
  have key := G.half_shift_blur a
  rw [mul_assoc S.half, G.jet_shift _ S.ε_mem ζ, BJ, ← mul_assoc (S.half * S.jetQ a S.ε), mul_assoc S.half (S.jetQ ..), JJ, mul_assoc S.half (S.jetQ ..), ← BJ] at key
  replace key := congrArg (·.image K) key
  simp only [im, ZK] at key
  rw [← im (G.shift S.plainC ..), G.shift_jet _ S.ε_mem ζ, ← im (S.jetQ ..), G.jet_shift _ S.ε_mem ζ] at key
  obtain ⟨f, gf⟩ := S.exists_gives_shift (len_le (t := 1 / 2) (by norm_num)) fun _ => neg_mem X_mem
  have inv := (gf.mul (S.gives_half.mul S.gives_blur)).unique S.gives_half (.of_forall fun _ => .of_forall fun _ => shiftMatrix_cancel (len_le (by norm_num) _))
  have half := excess_image_of_idempotent oH (S.jet_mul_of_le _ le_rfl) (Class.HasMap.image (On.mono oC (by sites)) (X := K) (by sites))
    (Class.HasMap.image (On.mono oJ (by sites)) (X := K) (by sites))
  have oBK : On S.linesᶜ (S.blur.image K) := Class.HasMap.image (On.mono oB (by sites)) (by sites)
  have d : dist (S.blur.image ((S.jetQ a S.ε).image K)) ((S.jetQ a S.ε).image K) = S.ε * dist (S.blur.image K) K := by
    rw [← im, BJ, im, dist_eq_excess_add_excess, excess_image_of_idempotent oJ JJ oBK (by sites), excess_image_of_idempotent oJ JJ (by sites) oBK, ← mul_add, S.rk_jet _ S.ε_pos.le,
      min_eq_left (by linarith [S.ε_le]), dist_eq_excess_add_excess]
  rw [S.rk_jet _ (by norm_num), min_eq_left (by norm_num)] at half
  have low := excess_mono₃ (le_refl ((G.shift S.plainC a a S.ε S.zeta).image K))
    (Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (mem_of_on (X := K) oJ (by sites) m))
  suffices _ ≤ dist (S.blur.image ((S.jetQ a S.ε).image K)) ((S.jetQ a S.ε).image K) by linarith [half.ge.trans this]
  rw [← inv]; simp only [im]
  grw [Lin.Map.excess_image_le₄, excess_triangle₄ _ (S.half.image ((S.jetQ a S.ε).image K)), ← key]
  refine add_le_add ((Lin.Map.excess_image_le₄ ..).trans (.trans ?_ ((G.shift S.plainZ a a S.ε S.zeta).excess_image_le₄ ..))) (Lin.Map.excess_image_le₄ ..)
  rw [← im (G.shift ..) (S.jetQ ..), G.shift_jet _ S.ε_mem ζ, ZK]

end Rig
end Setting
end RankTwoForms.Integers.Frobenius
