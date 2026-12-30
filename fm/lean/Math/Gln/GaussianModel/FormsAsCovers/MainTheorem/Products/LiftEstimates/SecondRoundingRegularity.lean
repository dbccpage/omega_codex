import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.ModuleCompatibility

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset FormsAsCovers.Summit.Transport
open Grand.Limit (Divisors IsConvex)

variable {P α : Type} [Divisors P] [Fintype α] {d q : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {a e h ℓ : Deg H} {Z Q : GradedSubmodules M}

def regularityTransferConstantCost (d : ℕ) : ℕ := (d + 2) * (1 + 2 ^ (d + 1) * (d + 2)) * (d + 1) ^ (2 * (d + 1) + 1) + 1

theorem exists_resolved (R : Lat.Resolution (GradedSubmodules.quot Z) q e ℓ) (φ : N ⟶ power (GradedSubmodules.quot Z) (R.κ 0)) (onto : ∀ a, Function.Surjective (φ.app a)) {U : GradedSubmodules N}
    (eq : ∀ a, U.1 (a + e) = .comap (φ.app _).hom ((R.map 0).app a).hom.range) (s : IsSheaf M) (t : IsSheaf N) (am : IsAmple (Y.all.rich H) h) (cℓ : IsConvex ℓ.1) (ce : IsConvex e.1)
    (low : IsConvex (h - e).1) (high : IsConvex (h - ((d + 2) * (d + 1)) • ℓ).1) : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = h ∧
      ∀ ⦃a δ⦄, IsConvex (a - (3 * d + 4) • h).1 → IsFlat Z h a (3 * d + 4) δ → submoduleKoszulLength 𝔸.cen 𝔸.h U a ≤ regularityTransferConstantCost d * (q * δ) := by
  have := s.lengths; have := t.lengths
  obtain ⟨𝔹, _, rfl⟩ : ∃ 𝔹, Same (Y.all.axes H) 𝔹 ∧ (d + 2) • 𝔹.h = h := ⟨(am.smul (show 0 < ((d + 2 : ℕ) : ℝ)⁻¹ by positivity)).axes, inferInstance,
    (Nat.cast_smul_eq_nsmul ℝ ..).symm.trans (smul_inv_smul₀ (by positivity) h)⟩
  have same := same_powers (𝔸' := 𝔹) (d + 1).succ_pos am
  refine ⟨_, same, rfl, fun a δ first flat => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ b, b + e = a := ⟨_, sub_add_cancel ..⟩
  let C := Second.torsion (z := 𝔹.cen) R cℓ (convex_of (convex_smul high (t := (d + 2)⁻¹) (by positivity)) (by match_scalars <;> field_simp; ring)) 𝔹.mem
  have deg := C.pow_deg (d + 2)
  have quot {b} (m : Dom (Y.all.rich H) (((3 * d + 4 : ℕ) : ℝ) • (d + 2) • 𝔹.h) (b - (a + e))) : submoduleKoszulLength (𝔹.cen ^ (d + 2)) ((d + 2) • 𝔹.h) (⊤ : GradedSubmodules (GradedSubmodules.quot Z)) b ≤ δ := by
    have k := (submoduleKoszulLength_map_two_of_three deg (GradedSubmodules.proj Z) ⊤ b).2.2
    rw [Second.map_proj, Second.pre_proj, top_inf_eq] at k
    exact k.trans (add_le_of_nonpos_of_le (s.submoduleKoszulLength_top_eq_zero (powers 𝔹 _ am) am.cv (convex_dom first am.cv m le_rfl)).le (flat (powers 𝔹 _ am) am.cv (convex_self _) m))
  have image := C.irregularity_first_image_le (a := a) fun m l j k => Second.koszulDefect_resolution_term_le R deg (quot (dom_trans am.cv (dom_of_le (R := m) (x := -m) ce low (by simp) rfl)
    (dom_of_le (R := j) (x := j) am.cv (convex_self _) (by simp) rfl) (by norm_cast; omega))) l
  rw [show GradedSubmodules.map (C.f 0) ⊤ = twist (GradedSubmodules.map φ U) e from GradedSubmodules.ext fun a => (Submodule.map_top _).trans
    ((congrArg _ (eq a)).trans (Submodule.map_comap_eq_of_surjective (onto _) _)).symm, submoduleKoszulLength_twist] at image
  have x := (submoduleKoszulLength_map_two_of_three deg φ U (a + e)).1; have y := (submoduleKoszulLength_map_two_of_three deg φ ⊤ (a + e)).2.1
  rw [inf_of_le_right (a := U) fun b => by rw [← sub_add_cancel b e]; exact (Submodule.comap_mono bot_le).trans (eq _).ge] at x
  rw [top_inf_eq, show GradedSubmodules.map φ ⊤ = ⊤ from top_unique fun a v _ => (onto a v).imp fun _ e => ⟨trivial, e⟩] at y
  have z := Second.koszulDefect_resolution_term_le R deg (quot (b := a + e) (dom_of_le (x := 0) ce low (by simp; positivity))) (le_refl 0)
  have top : submoduleKoszulLength (𝔹.cen ^ (d + 2)) ((d + 2) • 𝔹.h) (⊤ : GradedSubmodules N) (a + e) = 0 := t.submoduleKoszulLength_top_eq_zero (powers 𝔹 _ am) am.cv (convex_add first (convex_nsmul am.cv (3 * d + 4)))
  refine x.trans ?_
  rw [regularityTransferConstantCost]; push_cast at image z ⊢; linarith only [image, y, z, top]

def onRows (π : Shifted M 0) : M ⟶ M := ⟨fun a => ModuleCat.ofHom (π.app a a), fun a b x => ModuleCat.hom_ext (LinearMap.ext (π.comm (add_zero a) (add_zero b) x))⟩

variable {π : Shifted M 0}

theorem mem_image {v} : v ∈ (π.map ⊤).1 a ↔ ∃ w, π.app a a w = v := by rw [π.map_apply (add_zero a)]; simp

theorem koszulDefect_image_nonpos (s : IsSheaf M) (p : ∀ a : Deg H, IsConvex a.1 → ∀ v, π.app a a (π.app a a v) = π.app a a v) (𝔸 : Axes (Y.all.deg H) d) [Same (Y.all.axes H) 𝔸] (c : IsConvex 𝔸.h.1)
    (q : IsConvex a.1) : submoduleKoszulLength 𝔸.cen 𝔸.h (π.map ⊤) a ≤ 0 :=
  have := s.lengths
  (submoduleKoszulLength_le_of_retract (z := 𝔸.cen) (Z := ⊤) 𝔸.mem (onRows π) fun j => ⟨fun v _ => mem_image.2 ⟨v, rfl⟩, fun _ m =>
    ⟨trivial, let ⟨w, e⟩ := mem_image.1 m; e ▸ p _ (convex_add q (convex_nsmul c j) rfl) w⟩⟩).trans (s.submoduleKoszulLength_top_eq_zero 𝔸 c q).le

variable (y : Fin (d + 1) → α → α → Subring.center (Y.all.Alg H))

variable (e) in
def relate (S Z : GradedSubmodules M) : GradedSubmodules (power M α) := GradedSubmodules.pow α Z ⊔ univ.sup fun l => (Shifted.matrix fun i j => .central M e (y l i j)).map (GradedSubmodules.pow α S)

theorem relate_le {S} (l : Z ≤ S) : relate e y S Z ≤ GradedSubmodules.pow α S := sup_le (fun a _ m j i => l a (m j i)) <| Finset.sup_le <| by
  rintro l - a _ ⟨v, m, rfl⟩ j -
  rw [Shifted.matrix_apply]; exact Submodule.sum_mem _ fun i _ => GradedSubmodules.act_mem S (m i trivial) ..

theorem relate_proj (h : ∀ a, ∀ v ∈ Q.1 a, π.app a a v ∈ Z.1 a) : relate e y ⊤ Q ≤ pre (onRows (π.pow α)) (relate e y (π.map ⊤) Z) :=
  sup_le (fun a _ m => Submodule.mem_sup_left fun j i => h a _ (m j i)) <| Finset.sup_le <| by
    rintro l m a _ ⟨v, -, rfl⟩
    refine Submodule.mem_sup_right (Finset.le_sup (f := fun l => (Shifted.matrix fun i j => .central M e (y l i j)).map (GradedSubmodules.pow α (π.map ⊤))) m a
      ⟨fun j => π.app _ _ (v j), fun j _ => mem_image.2 ⟨_, rfl⟩, funext fun j => ?_⟩)
    change _ = π.app a a ((Shifted.matrix _).app _ a v j)
    rw [Shifted.matrix_apply, Shifted.matrix_apply, map_sum]; exact sum_congr rfl fun i _ => (π.comm (add_zero _) (add_zero a) ..).symm

theorem koszulDefect_relate_image_le [HasLengths M] (p : ∀ a : Deg H, IsConvex a.1 → ∀ v, π.app a a (π.app a a v) = π.app a a v) (l : Z ≤ π.map ⊤) (𝔸 : Axes (Y.all.deg H) d) (c : IsConvex 𝔸.h.1)
    (q : IsConvex a.1) : submoduleKoszulLength 𝔸.cen 𝔸.h (relate e y (π.map ⊤) Z) a ≤ submoduleKoszulLength 𝔸.cen 𝔸.h (relate e y ⊤ Z) a := by
  refine submoduleKoszulLength_le_of_retract (z := 𝔸.cen) 𝔸.mem (onRows (π.pow α)) fun j => ?_
  have fix {v} (m : v ∈ (GradedSubmodules.pow α (π.map ⊤)).1 (a + j • 𝔸.h)) : (onRows (π.pow α)).app _ v = v := funext fun i =>
    let ⟨w, e⟩ := mem_image.1 (m i trivial); show π.app _ _ (v i) = v i from e ▸ p _ (convex_add q (convex_nsmul c j) rfl) w
  have le : relate e y (π.map ⊤) Z ≤ relate e y ⊤ Z := by unfold relate; rw [pow_top]; exact sup_le_sup_left (sup_mono_fun fun _ _ => (Shifted.gc _).monotone_l le_top) _
  refine ⟨fun v m => ?_, fun v m => ⟨le _ m, fix (relate_le y l _ m)⟩⟩
  obtain ⟨u, i, w, k, rfl⟩ := Submodule.mem_sup.1 m
  rw [map_add, fix fun j m => l _ (i j m)]
  exact add_mem (Submodule.mem_sup_left i) ((sup_le_sup_right (fun a _ m j i => bot_le (a := Z) a (m j i)) _ : relate e y (π.map ⊤) ⊥ ≤ _) _
    (relate_proj (Q := ⊥) (Z := ⊥) y (fun _ _ z => (congrArg _ z).trans (map_zero _)) _ (Submodule.mem_sup_right k)))

end Rough

namespace First

open Grand Grand.Limit RamanujanBound Finset Filter Topology Products.Lat Products.Lat.Stage
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E : Stage F} (K' : Rounding F.second)

theorem twice_apply (S Z : E.Sub) (n) : twice K' S Z n = Rough.relate (F.deg (Dir.two.by K'.e) n)
    (fun l j k => (E.Y n).all.cen (F.deg (Dir.two.by K'.e) n) ⟨_, (F.two.forms_mem _ (K'.mem l n j k)).1⟩) (S n) (Z n) := congrArg (Z.pow K'.toMult n ⊔ ·) (Finset.sup_apply ..)

theorem twice_top (Z : E.Sub) : twice K' ⊤ Z = K'.rel E ⊔ Z.pow _ := by
  rw [twice, sup_comm, show Sub.pow K'.toMult (⊤ : E.Sub) = ⊤ from top_unique fun _ _ _ _ _ _ => trivial]; rfl

variable (d) in
theorem exists_flat_twice (R : ℕ) : ∃ N : ℕ, ∃ C ≥ (0 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Frame ι X H} {E : Stage F} {K' : Rounding F.second} {b π h o δ} {Z : E.Sub},
    K'.IsGood b → IsProj π → Z ≤ summand π → h.Pos → ((d + 2) * (d + 1)) • Dir.two.by K'.ℓ ≤ h → N • h ≤ o → 0 < δ → Z.Flat h o N δ → (twice K' (summand π) Z).Flat h o R (C * δ) := by
  obtain ⟨N, C, one, ball⟩ := Rough.exists_flat d R
  refine ⟨3 * d + 4 + N, C * (Rough.regularityTransferConstantCost d + 2 ^ (d + 1)), by positivity, fun {P ι _ X H F E K' b π h o δ Z} good p le pos high first δ0 flat => ?_⟩
  obtain ⟨r⟩ := good.resolves Z
  have low : Dir.two.by K'.ℓ ≤ h := (le_self_nsmul zero_le (by positivity)).trans high
  obtain ⟨t, eq⟩ := exists_add_of_le first
  have null (j i : ℕ) : gap ((3 * d + 4) • h + t + j • h + i • h) (principal (twice K' ⊤ Z)) (principal r.Z) < δ := by
    rwa [twice_top, gap, excess_eq_zero_of_le (Order.Ideal.principal_le_iff.2 (Order.Ideal.mem_principal.2 r.le)), zero_add, tendsto_nhds_unique (tendsto_excess₂ ..) (r.null (F.near_deg _)
      (.of_forall (F.convex_le (le_add_right (le_add_right (le_add_right (low.trans (le_self_nsmul zero_le (by positivity)))))))))]
  filter_upwards [flat, (Set.finite_le_nat (2 * N)).eventually_all.2 fun j _ => eventually_koszulDefect_le_add (k := d + 1) fun i _ => null j i] with n flat null
  have am := F.ample_of_rest (pos _) (E.Y n) n
  replace first := F.deg_nsmul _ h n ▸ F.convex_le first n
  obtain ⟨𝔸, _, step, small⟩ := Rough.exists_resolved (r.R n) (r.φ n) (r.onto n) (r.eq n) (E.isSheaf n) ((K'.on E).isSheaf n) am (F.convex_deg ..) (F.convex_deg ..)
    (F.convex_le (K'.by_le.trans low) n) (F.deg_nsmul _ _ n ▸ F.convex_le high n)
  have := ball 𝔸 (c := F.deg o n) (Z := twice K' (summand π) Z n) (δ := (Rough.regularityTransferConstantCost d + 2 ^ (d + 1)) * δ * (K'.on E).unit n) ((K'.on E).isSheaf n)
  rw [step] at this small
  refine (this am (Rough.convex_ray (n := 0) first am.cv Rough.mem_ray N) fun a m => ?_).mono (le_of_eq (by ring))
  replace small := small (Rough.convex_ray first am.cv m _) (flat.move am.cv (Rough.dom_ray am.cv m) le_rfl)
  obtain ⟨j, l, rfl⟩ : ∃ j ≤ 2 * N, F.deg ((3 * d + 4) • h + t + j • h) n = a := by
    obtain ⟨j, l, rfl⟩ := m; rw [abs_le] at l
    obtain ⟨i, e⟩ := Int.eq_ofNat_of_zero_le (a := j + N) (by omega)
    exact ⟨i, by omega, by simp only [eq, F.deg_add, F.deg_nsmul, eq_sub_of_add_eq e]; module⟩
  refine le_trans ?_ ((null j l 𝔸.cen).trans ((add_le_add small le_rfl).trans_eq (by simp only [good.ν_eq]; ring)))
  rw [twice_apply, twice_apply, ← step]
  exact Rough.koszulDefect_relate_image_le _ (p n) (le n) 𝔸 (step ▸ am.cv) (F.convex_deg ..)

end FormsAsCovers.Summit.Products.First
