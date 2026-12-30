import Gln.GaussianModel.FormsAsCovers.Period.Local.FibreComplexes
import Gln.GaussianModel.FormsAsCovers.Period.Shtukas

namespace FormsAsCovers.Period.Local
open Grand Grand.Variety Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests FormsAsCovers.Tests.Stage Filter

variable {K P ι : Type} [GaussianFoundations.Laurent.OpField K] {d : ℕ} [Meets d P] {Ω : Set P} {w : ι → P → ℝ} {u U : P → ℝ}

variable (K P) in
def ForLarge (Q : ∀ T : Tests.Tower K (d + 1) P, T.space.Convex → Prop) : Prop :=
  ∃ (H₀ : P → ℝ) (t : Set (P → ℝ)), t.Countable ∧ t ⊆ units P ∧ ∀ S : ℕ → Tests.Stage K P, (∀ u ∈ t, ∀ᶠ n in late, (S n).Has u) →
    ∃ big, H₀ ∈ (tower S big).space.Convex ∧ ∀ H : (tower S big).space.Convex, H.1 - H₀ ∈ (tower S big).space.Convex → Q _ H

theorem ForLarge.mono {Q Q'} (h : ForLarge K P Q) (l : ∀ T H, Q T H → (Q' T H : Prop)) : ForLarge K P Q' :=
  let ⟨H, t, c, s, k⟩ := h; ⟨H, t, c, s, fun S m => (k S m).imp fun _ => And.imp_right fun q H e => l _ _ (q H e)⟩

theorem ForLarge.exists {Q} (h : ForLarge K P Q) (ex : Exist K P) : ∃ (S : ℕ → Tests.Stage K P) (big : _) (H : _), Q (tower S big) H := by
  obtain ⟨H, t, c, s, k⟩ := h
  exact (ex.stages c s).imp fun S m => (k S m).imp fun _ q => ⟨⟨H, q.1⟩, q.2 _ (by simp)⟩

structure AreFibres {P : Type} [Divisors P] (Ω : Set P) (w : ι → P → ℝ) : Prop where
  unit (i) : ∃ u ∈ units P, w i = u ⊔ 0 ∧ ∀ p, p ∈ Ω ↔ 0 ≤ u p
  apart : Pairwise fun i j => ∀ p ∈ Ω, min (w i p) (w j p) = 0

theorem exists_scalar {S : ℕ → Tests.Stage K P} (big) (m : u ∈ units P) (has : ∀ᶠ n in late, (S n).Has u) (h : ∀ p, p ∈ Ω ↔ u p ≤ 0) :
    ∃ c : Scalar (tower S big) Ω (-u ⊔ 0), c.z = u ⊔ 0 := by
  obtain ⟨φ, e⟩ : ∃ φ : ∀ n, (S n).E, ∀ᶠ n in late, ((S n).val · (φ n)) = u := skolem.1 has
  have mem {u} (m : u ∈ units P) {φ : ∀ n, (S n).E} (e : ∀ᶠ n in late, ((S n).val · (φ n)) = u) : (fun n => (S n).X.unit (φ n)) ∈ (tower S big).sec u :=
    (Tower.mem_sec (T := tower S big) (Q := fun n G => G (φ n)) ⟨.of_unit m, fun n => ⟨{φ n}, by simp, rfl⟩, .of_eq e⟩).2
      (.of_mem fun n => (S n).X.unit_mem fun _ => le_rfl)
  have k : u ⊔ 0 - -u ⊔ 0 = u := posPart_sub_negPart u
  refine ⟨⟨_, _, _, isFibre big m e h, le_sup_right, ?_, ?_, fun n => (S n).X.unit (-φ n), ?_,
    funext fun n => show (S n).X.unit (-φ n) * (S n).X.unit (φ n) = 1 by rw [← AddChar.map_add_eq_mul]; simp⟩, rfl⟩
  · rw [k]; exact ⟨fun n G => G (φ n), .of_unit m, fun n => ⟨{φ n}, by simp, rfl⟩, .of_eq e⟩
  · rw [k]; exact mem m e
  · rw [← neg_sub, k]; exact mem (neg_mem m) (e.mono fun _ e => by ext; simp [← e])

theorem AreFibres.forLarge [Algebra ℚ K] [Countable ι] (h : AreFibres Ω w) (cv : IsConvex U) (pos : 0 < volume (U ⊔ 0)) {Q : Sheaves P × Sheaves Ω → Prop}
    (q : ∀ᶠ T in (total P).rich ×ˢ (Global.space Ω).rich, Q T) : ForLarge K P fun T H =>
      ∃ F : Tests.Filtration (T.space.onSet Ω) (d + 1) (ι → PowerSeries T.Ring), ∀ (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R],
        Q (T.whole.sheaves H R, F.sheaves (polarOn Ω H) R) ∧ ∃ ρ, ∀ i, Embeds Subtype.val (T.whole.sheaves H R) (F.sheaves (polarOn Ω H) R) (w i) ρ euler euler := by
  obtain ⟨_, a, _, b, q⟩ := eventually_prod_iff.1 q
  obtain ⟨⟨s, l, c, a⟩, s', l', c', b⟩ := And.intro (Space.exists_countable_of_eventually_rich a) (Space.exists_countable_of_eventually_rich b)
  choose! f cf ef using fun v (m : v ∈ s') => l' m
  choose u mu eu mem using h.unit
  obtain ⟨H₀, t, count, sub, k⟩ := exists_polar (K := K) (U := U) (((c.union (c'.image f)).union ((Set.countable_range w).union
    (Set.countable_range fun i => -u i ⊔ 0))).insert U) (by
      rintro _ (rfl | (m | ⟨v, m, rfl⟩) | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [cv, l m, cf v m, eu i ▸ Divisors.sup_mem (Divisors.unit_mem (mu i)) (Divisors.unit_mem (zero_mem _)),
        Divisors.sup_mem (Divisors.unit_mem (neg_mem (mu i))) (Divisors.unit_mem (zero_mem _))]) (.inl rfl) pos
  refine ⟨H₀, _, count.union (Set.countable_range (-u ·)), Set.union_subset sub (Set.range_subset_iff.2 fun i => neg_mem (mu i)), fun S has =>
    (k S fun _ m => has _ (.inl m)).imp fun big => And.imp_right fun k H le => ?_⟩
  have dom v m := show v ∈ (tower S big).space.Convex ∧ v ∈ (tower S big).space.under H from (k v (.inr m)).elim fun n ⟨c, p, k⟩ => by
    exact ⟨n, c, add_mem (PointedCone.smul_mem _ p.le H.2) n, by convert add_mem (PointedCone.smul_mem _ p.le le) k using 1; module⟩
  have (i : ι) : ∃ c : Scalar (tower S big) Ω (w i), c.z = -u i ⊔ 0 := by
    have := exists_scalar (Ω := Ω) big (neg_mem (mu i)) (has _ (.inr ⟨i, rfl⟩)) (by simpa using mem i)
    rwa [neg_neg, ← eu] at this
  choose x ex using this
  refine (exists_embeds x h.apart H fun i => ⟨(dom _ (.inr (.inl ⟨i, rfl⟩))).2, (dom _ (.inr (.inr ⟨i, (ex i).symm⟩))).2⟩).imp fun F e R _ _ _ =>
    ⟨q (a _ fun v m => (Tests.Filtration.mem_nef ..).2 (dom v (.inl (.inl m)))) (b _ fun v m => (F.mem_nef _).2 ?_), e R⟩
  obtain ⟨n, o⟩ := dom _ (.inl (.inr ⟨v, m, rfl⟩))
  rw [ef v m]
  exact ⟨⟨_, n, rfl⟩, (degOn Ω H ⟨_, o⟩).2⟩

end FormsAsCovers.Period.Local
