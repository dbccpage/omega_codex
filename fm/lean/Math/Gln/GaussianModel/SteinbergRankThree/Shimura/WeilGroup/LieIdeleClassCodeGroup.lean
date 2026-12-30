import Gln.GaussianModel.RankTwo.BaseField.RayClass.Existence
import Gln.GaussianModel.RankTwo.BaseField.RayClass.LargerCovers

noncomputable section
namespace SteinbergRankThree.Weil
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology RayClassTheory
open GaussianFoundations.Ideles (Place pnorm DegOne primeClass Onto)
open Maass.Legs hiding Splits
variable {L : Lin} [World L] [Sheaves L] [Places L] {F : Type} [Field F] [NumberField F] {Θ : Integers.Theta L} {Y Z : Flow}
  {div : Place F → L.Div} {N : Cover Θ Z} {Q : Z → Prop}

variable (N) in
def usual : Filter Z := (likely Θ.primes).bind fun x => 𝓟 {w | ∃ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 ∧ IsConj u w}

theorem eventually_usual : (∀ᶠ w in usual N, Q w) ↔
    ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → ∀ w, IsConj u w → Q w :=
  eventually_bind.trans (eventually_congr (.of_forall fun _ => ⟨fun h u a b _ c => h ⟨u, a, b, c⟩, fun h w ⟨u, a, b, c⟩ => h u a b w c⟩))

theorem usual_conj (h : ∀ᶠ w in usual N, Q w) (g : Z) : ∀ᶠ w in usual N, Q (g⁻¹ * w * g) :=
  eventually_usual.2 ((eventually_usual.1 h).mono fun _ h u a b _ c => h u a b _ (c.trans (isConj_iff.2 ⟨g⁻¹, by simp⟩)))

variable [HasCopies L]

theorem dense_usual (h : ∀ᶠ w in usual N, Q w) {z : Z} {V} (v : V ∈ 𝓝 z) : ∀ᶠ t in atTop, ∃ y ∈ V, Q (y * Z.real t) := by
  obtain ⟨r, p, ball⟩ := Metric.mem_nhds_iff.1 v
  filter_upwards [Square.dense_periods N (eventually_usual.1 h) z p] with t ⟨u, w, q, c, d⟩
  obtain ⟨g, rfl⟩ := isConj_iff.1 c.symm
  refine ⟨g * (u * Z.real (-t)) * g⁻¹, ball (by simpa using d), q _ (isConj_iff.2 ⟨g, ?_⟩)⟩
  rw [mul_assoc _ g⁻¹, ← Z.real_comm t]; simp [mul_assoc, Z.real_neg]

variable {q : Onto F Y} {A : Y → L.Sub Unit} (C : LieCode div q A) (f : Factors Θ.primes div) (fields : HasNumberFields Θ) (m : ∀ y, N.field (A y))
include C f

theorem exists_lie {V : Set Z} (v : V ∈ 𝓝 1) : ∃ (Z' : Flow) (N' : Cover Θ Z') (g : Z.Hom Z') (m' : ∀ y, N'.field (A y)), Z'.Lie ∧
    (∀ u, g u = 1 → u ∈ V) ∧ (∀ u y, N'.act (g u) (A y) = N.act u (A y)) ∧ (∀ u, g u ∈ group N' m' ↔ u ∈ group N m) ∧
    ∀ {v}, ∀ u ∈ N.act.periods v, g u ∈ N'.act.periods v := by
  obtain ⟨a, act⟩ := RayClassTheory.exists_hom N m C.uniformContinuous.continuous C.faithful
  obtain ⟨V', v', small⟩ := C.lie
  obtain ⟨Z', g, lie, ker⟩ := exists_lie_hom (inter_mem v
    ((C.isOpen f N m).isOpenMap_subtype_val.image_mem_nhds ((map_continuous a).tendsto' 1 1 (map_one a) v')))
  obtain ⟨N', mem, e⟩ := N.exists_quotient g
  have m' y : N'.field (A y) := mem.2 ⟨m y, fun u k => by
    obtain ⟨u, -, rfl⟩ := (ker u k).2
    have : a u = 1 := (small (((g : Z →* Z').ker.subgroupOf _).map (a : group N m →* Y)) (by
      rintro _ ⟨w, k, rfl⟩; exact Subtype.val_injective.mem_set_image.1 (ker w k).2)).le ⟨u, k, rfl⟩
    rw [(act u).2, this, mul_one]⟩
  have r : Restricts N N' g.1 := ⟨fun _ _ _ k => (mem.1 k).1, g.surjective, g.pos_map, fun u _ k => e u k⟩
  exact ⟨Z', N', g, m', lie, fun u k => (ker u k).1, fun u y => e u (m' y), fun u => exists_congr fun _ => by simp [e u (m' _)], fun _ => r.periods⟩

include fields

theorem index_group : (group N m).index = Module.finrank ℚ F := by
  obtain ⟨Z', N', g, m', lie, -, -, mem, -⟩ := exists_lie C f m univ_mem
  obtain ⟨P, e, -⟩ := C.exists_part f fields N' m' lie
  rw [← P.index, e, ← Subgroup.index_comap_of_surjective _ (f := (g : Z →* Z')) g.surjective]
  exact congrArg _ (Subgroup.ext fun u => (mem u).symm)

theorem group_le {T : Subgroup Z} (o : IsOpen (T : Set Z)) (h : ∀ᶠ x in most Θ.primes, ∀ 𝔭, x ∈ Square.selecting Θ.primes div 𝔭 →
    ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → u ∈ T) : group N m ≤ T := fun z k => by
  obtain ⟨Z', N', g, m', lie, ker, -, mem, per⟩ := exists_lie C f m (o.mem_nhds T.one_mem)
  obtain ⟨P, e, -⟩ := C.exists_part f fields N' m' lie
  obtain ⟨t, k, e : g t = _⟩ := P.le_of_most (T := T.map (g : Z →* Z')) (g.isOpenMap _ o) (by
    filter_upwards [h, most_le_likely N.exists_period, most_le_likely (period_unique N' lie)] with x h ⟨u, a, b⟩ unique 𝔭 s w c d
    exact ⟨u, h 𝔭.1 ⟨pnorm_eq s.mem, s⟩ u a b, unique _ (per u a) w c (by simp [b, d])⟩) (e ▸ (mem z).2 k)
  exact (T.mul_mem_cancel_left (inv_mem k)).1 (ker _ (by simp [e]))

theorem usual_class : ∀ᶠ w in usual N, w ∈ group N m → ∃ 𝔭 : DegOne F, (∀ y, N.act w (A y) = A (y * q.map (primeClass 𝔭.1))) ∧
    ∀ h : Z, (∀ y, N.act (h⁻¹ * w * h) (A y) = A (y * q.map (primeClass 𝔭.1))) → h ∈ group N m := by
  have := q.isMulCommutative
  obtain ⟨Z', N', g, m', lie, -, act, mem, per⟩ := exists_lie C f m univ_mem
  obtain ⟨P, e, frob⟩ := C.exists_part f fields N' m' lie
  obtain ⟨a, spec⟩ := RayClassTheory.exists_hom N' m' C.uniformContinuous.continuous C.faithful
  have conj {𝔭 u} (c : IsConj (P.Fr 𝔭) u) (y) : N'.act u (A y) = A (y * q.map (primeClass 𝔭.1)) :=
    ((spec (Subgroup.inclusion e.le u)).2 y).trans (by rw [← map_eq_of_isConj a ((Subgroup.inclusion e.le).map_isConj c), ← (spec _).2]; exact frob ..)
  refine eventually_usual.2 ?_
  filter_upwards [P.exists_prime, tendsto_fst_likely.eventually (eventually_degOne.2 P.mem_of_conj)] with x ex inside u a b w c k
  replace ex {w} (c : IsConj u w) (k : w ∈ group N m) := ex _ (per u a) (by simpa) ⟨g w, e ▸ (mem w).2 k⟩ ((g : Z →* Z').map_isConj c)
  obtain ⟨𝔭, c₁⟩ := ex c k
  have pos : Z'.pos (P.Fr 𝔭) = Z.pos w := (pos_of_isConj (P.S.subtype.map_isConj c₁.symm)).trans (g.pos_map w)
  refine ⟨𝔭, fun y => (act ..).symm.trans (conj c₁ y), fun h same => ?_⟩
  obtain ⟨𝔮, c₂⟩ := ex (w := h⁻¹ * w * h) (c.trans (isConj_iff.2 ⟨h⁻¹, by simp⟩)) ⟨_, by simp [← pos, P.pos_Fr], same⟩
  have pos' : Z'.pos (P.Fr 𝔮) = Z.pos w := (pos_of_isConj (P.S.subtype.map_isConj c₂.symm)).trans (by simp)
  obtain rfl : 𝔭 = 𝔮 := Subtype.ext <| by_contra fun ne => one_ne_zero <| And.left <| q.independent C.ker ne (m := 1) (n := 1) <| by
    rw [zpow_one, zpow_one]
    refine inv_mul_eq_one.1 (C.faithful _ (by simp [← P.pos_Fr, pos, pos']) fun y => ?_)
    rw [← mul_assoc, ← conj c₂, act, same, inv_mul_cancel_right]
  obtain ⟨s, k⟩ := isConj_iff.1 c₁
  replace k : s.1 * P.Fr 𝔭 * s.1⁻¹ = g w := congrArg Subtype.val k
  have := inside 𝔭 (P.pnorm_eq_of_pos (by rw [pos, pos_of_isConj c, b])) _ ((g h)⁻¹ * s) c₂ (by simp [← k, mul_assoc])
  exact (mem h).1 (e ▸ inv_mem_iff.1 ((P.S.mul_mem_cancel_right s.2).1 this))

end SteinbergRankThree.Weil
