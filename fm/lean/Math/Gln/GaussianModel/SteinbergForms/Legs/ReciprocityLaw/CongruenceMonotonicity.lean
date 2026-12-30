import Gln.GaussianModel.SteinbergForms.Legs.ReciprocityLaw.WeilGroupConjugates
import Gln.GaussianModel.SteinbergForms.Legs.Germs

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology Lin.Sub
open SteinbergForms.Theta (Config)
open SteinbergRankThree (Origin)

variable {O : Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} {α ι : Type} [Fintype α] [Finite ι] {ε : ℝ}

namespace Twist

theorem tendsto_u : Tendsto u (twisted C) (remote C.Z) :=
  tendsto_comap_iff.2 ((tendsto_log_prime.comp (tendsto_comap.comp tendsto_prime)).congr fun t => t.pos_u.symm)

theorem rk_sup {X Y : O.L.Sub ι} (x : C.N.field X) (y : C.N.field Y) (e : 0 < ε) :
    ∀ᶠ t in twisted C, rk (X ⊔ Y) ≤ rk (redAt t.x.2 t.ord (C.N.act t.low X) ⊔ redAt t.x.2 t.ord (C.N.act t.low Y)) + ε := by
  replace e : 0 < ε / 5 := by positivity
  choose H A a d h using controlled_act_of_mem_field C.N x _ e
  choose K B b c k using controlled_act_of_mem_field C.N y _ e
  filter_upwards [cost_eventually_twisted_le_of_height_small (K := H + K) (fun z => (cost_lengthBound_sup (a z) (b z)).le (by
    linarith [h z, k z, Degrees.ht_nonneg (Bdl.inf (a z) (b z)), Degrees.ht_nonneg (Bdl.sup (a z) (b z))])) e] with t l
  have h₁ := (abs_rk_sub_le ..).trans ((dist_sup_sup ..).trans (add_le_add (d t.low) (c t.low)))
  have h₂ := (abs_rk_sub_le ..).trans ((dist_sup_sup ..).trans (add_le_add (((redAt t.x.2 t.ord).dist_le ..).trans (d t.low))
    (((redAt t.x.2 t.ord).dist_le ..).trans (c t.low))))
  rw [← (C.N.act t.low).map_sup x y, (C.N.act t.low).rk_eq (C.N.field.sup x y)] at h₁
  linarith [abs_le.1 h₁, abs_le.1 h₂]
end Twist

def Crosses (A : C.Z → O.L.Sub ι) : Prop := ∀ ε > 0, ∀ᶠ z in remote C.Z, ∀ᶠ t in twisted C,
  dist (redAt t.x.2 t.ord (C.N.act t.low (A (z * t.u)))) (redAt t.x.2 t.ord (C.N.act t.low (A z))) ≤ ε

theorem eventually_twice {Q : C.Z → Prop} (h : ∀ᶠ z in remote C.Z, Q z) : ∀ᶠ z in remote C.Z, ∀ᶠ t in twisted C, Q z ∧ Q (z * t.u) :=
  h.mono fun z q => (((tendsto_mul_remote z 1).comp Twist.tendsto_u).eventually h).mono fun _ k => ⟨q, by simpa using k⟩

theorem Formula.crosses (f : Formula C.N ι) : Crosses f.eval := fun ε e => by
  replace e : 0 < ε / 20 := by positivity
  have y := C.N.field.comap (f := (.fst : Mat (f.κ ⊕ ι) _)) f.y
  have eq z : f.eval z = (C.N.act z (f.Y.comap .fst) ⊓ f.X).map .snd := by rw [(C.N.act z).map_comap _ f.y]; rfl
  generalize f.Y.comap (.fst : Mat (f.κ ⊕ ι) _) = Y at y eq
  have m z := C.N.field.inf (C.N.act.mem z y) f.x
  have t := (Tends.snd tendsto_id y).inf tendsto_id (.fst tendsto_id f.x)
  filter_upwards [eventually_twice ((Metric.tendsto_nhds.1 (t.tendsto_rk tendsto_id) _ e).and
    (Metric.tendsto_nhds.1 ((t.map tendsto_id .snd).tendsto_rk tendsto_id) _ e))] with z h
  filter_upwards [h, Twist.crossing (C.N.act.mem z y) e, Twist.rk_sup (C.N.act.mem z y) f.x e, Twist.rk_sup (m z) (Y := ker .snd) (by in_class) e] with t h c a b
  simp only [eq, (C.N.act _).map_map _ (m _)]
  let φ := redAt t.x.2 t.ord
  let M z := C.N.act t.low (C.N.act z Y ⊓ f.X)
  change dist (φ ((M _).map _)) (φ ((M z).map _)) ≤ _
  have le z : φ (M z) ≤ φ (C.N.act t.low (C.N.act z Y)) ⊓ φ (C.N.act t.low f.X) := by
    simp only [M, (C.N.act _).map_inf (C.N.act.mem z y) f.x, φ.inf_le]
  have r z : rk (φ (M z)) = rk (C.N.act z Y ⊓ f.X) := (φ.rk_eq _).trans ((C.N.act _).rk_eq (m z))
  have s z : rk (φ ((M z).map .snd)) = rk ((C.N.act z Y ⊓ f.X).map .snd) := by
    rw [φ.rk_eq, ← (C.N.act _).map_map _ (m _), (C.N.act _).rk_eq (C.N.field.map (m z))]
  rw [C.N.act.mul_apply _ _ (C.N.act.mem z y), C.N.act.apply_apply z _ y] at c
  have key : exc (φ (M (z * t.u))) (φ (M z)) ≤ 2 * (ε / 20) := by
    nth_grw 1 [le, excess_triangle₄ _ (φ (C.N.act t.low (C.N.act z Y)) ⊓ φ (C.N.act t.low f.X)), excess_inf_right_le, excess_le_dist₂]
    have := rk_sup_add_inf (φ (C.N.act t.low (C.N.act z Y))) (φ (C.N.act t.low f.X))
    rw [φ.rk_eq, φ.rk_eq, (C.N.act _).rk_eq f.x, (C.N.act _).rk_eq (C.N.act.mem z y)] at this
    linarith [excess_of_ge₂ (le z), r z, rk_sup_add_inf (C.N.act z Y) f.X]
  have loss : exc (φ ((M z).map .snd)) ((φ (M z)).map .snd) ≤ ε / 20 := by
    have k : C.N.act t.low (ker .snd : O.L.Sub (f.κ ⊕ ι)) = ker .snd := C.N.act.const _ (by in_class)
    rw [excess_of_ge₂ (φ.map_le ..), φ.rk_eq, rk_map_sub_eq, ← k, ← (C.N.act _).map_sup (m z) (by in_class),
      (C.N.act _).rk_eq (C.N.field.sup (m z) (by in_class))]
    linarith
  have := (excess_mono₃ le_rfl (φ.map_le (M (z * t.u)) .snd)).trans (excess_map_le₃ .snd (φ (M z)) _)
  rw [excess_swap₂ (φ (M _)), r, r] at this
  simp only [id, Real.dist_eq, abs_lt] at h
  grw [dist_comm, dist_eq_two_mul_excess, s, s, excess_triangle₄ _ ((φ (M z)).map .snd)]
  linarith

theorem crosses_germ (B : (LegField C.N).Sub ι) : Crosses (germ B) := fun ε e => by
  replace e : 0 < ε / 3 := by positivity
  obtain ⟨f, -, d⟩ := tends_iff_formula.1 (tends_germ B tendsto_id) _ e
  filter_upwards [eventually_twice d, f.crosses _ e] with z a b
  filter_upwards [a, b] with t a b
  have k z := ((redAt t.x.2 t.ord).dist_le ..).trans_eq ((C.N.act t.low).dist_eq (germ_mem B z) (f.eval_mem z))
  refine (dist_triangle4 ..).trans ((add_le_add_three (k _) b ((dist_comm ..).trans_le (k z))).trans ?_)
  simp only [id] at a; linarith

variable [C.Usual] {I : Type} {x : GalQ → ℝ → Config O.L α} {x' : I → GalQ → ℝ → Config O.L α} {R : Prime → I → Prop} {Y : α → O.L.Sub Unit} {S : Set Site}

theorem Precedes.count_le (r : Precedes O.W x x' R) (h : IsPoint O.W x) (y : ∀ j, C.N.field (Y j)) (s : S.Countable) (e : 0 < ε) :
    ∀ᶠ t in twisted C, ∀ i, R t.P i → IsPoint O.W (x' i) → ∀ Y' : α → O.L.Sub Unit, (∀ j, C.N.field (Y' j)) → (∀ j, On S (Y' j)) → (x' i 1 0).count Y' ≤
      (x 1 0).count Y + ∑ j, dist (redAt t.x.2 t.ord (C.N.act t.low (Y' j))) (redAt t.x.2 t.ord (C.N.act t.low (Y j))) + ε :=
  (Reduces.twisted r y s e).mono fun t k i r h' Y' y' o => by
    rw [← h.count_act y 1 0 t.low, ← h'.count_act y' 1 0 t.low, t.gal_low, mul_one, zero_add]
    exact k (i, _, _) _ ⟨rfl, rfl, by rwa [inv_smul_smul]⟩ fun j => C.N.act.on _ (y' j) (o j)

theorem eventually_count_le (B : α → (LegField C.N).Sub Unit) (e : 0 < ε) : ∀ᶠ z in remote C.Z, ∀ {I : Type} {x x'} {R : Prime → I → Prop}, Precedes O.W x x' R →
    IsPoint O.W x → ∀ᶠ t in twisted C, ∀ i, R t.P i → IsPoint O.W (x' i) →
      (x' i 1 0).count (fun j => germ (B j) (z * t.u)) ≤ (x 1 0).count (fun j => germ (B j) z) + ε := by
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e (Fintype.card α + 1)
  choose S s o using fun j => (germ_spec (B j)).2.1.exists_on
  filter_upwards [eventually_all.2 fun j => crosses_germ (B j) δ p] with z c I x x' R r h
  filter_upwards [eventually_all.2 c, r.count_le h (fun j => germ_mem (B j) z) (Set.countable_iUnion s) p] with t c k i r h'
  grw [k i r h' _ (fun _ => germ_mem ..) fun j => On.mono (o j _) (Set.subset_iUnion S j), Finset.sum_le_sum fun j _ => c j]
  simp; linarith

end SteinbergForms.Legs
