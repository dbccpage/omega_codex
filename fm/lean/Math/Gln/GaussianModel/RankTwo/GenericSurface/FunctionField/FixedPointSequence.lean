import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.Members
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.UltraproductTypes

noncomputable section
namespace RankTwoForms.Generic
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology TopologicalSpace

section
variable {T : Type} (l : Filter T)

def sequences : Filter (ℕ → T) := .ofCountableInter {A | ∃ f ≥ l, f.IsCountablyGenerated ∧ ∀ P, Tendsto P atTop f → P ∈ A}
  (fun S c h => by
    have := c.to_subtype
    choose f le _ m using fun A : S => h A.2
    exact ⟨⨅ A, f A, le_iInf le, inferInstance, fun P t A a => m ⟨A, a⟩ P (tendsto_iInf.1 t _)⟩)
  fun _ _ ⟨f, le, c, m⟩ s => ⟨f, le, c, fun P t => s (m P t)⟩

instance : CountableInterFilter (sequences l) := Filter.countableInter_ofCountableInter ..

instance [l.NeBot] : (sequences l).NeBot := ⟨fun e => by
  obtain ⟨f, le, _, m⟩ := empty_mem_iff_bot.2 e
  have := neBot_of_le le
  exact f.exists_seq_tendsto.elim m⟩

theorem sequences_mono {l'} (h : l ≤ l') : sequences l ≤ sequences l' := fun _ ⟨f, le, c⟩ => ⟨f, h.trans le, c⟩

variable {l} in
theorem eventually_sequences {p : T → Prop} (h : ∀ᶠ x in l, p x) : ∀ᶠ P in sequences l, ∀ᶠ n in atTop, p (P n) :=
  ⟨𝓟 {x | p x}, le_principal_iff.2 h, inferInstance, fun _ => tendsto_principal.1⟩

end

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Y : Coordinate W} {Ω : Lin} [Tensor Ω]

def IsUniformlyEventual (Y : Rules W) : Prop := ∀ (α : Type) [Finite α] (x : α → Letter), ∀ ε > 0, ∃ ξ > 0, ∀ P : Problem, P.α = 0 →
  (∀ a, Y.ex ((x a).problem P) ≤ Y.least (x a) + ξ) →
    ∀ᶠ Q in genericLimit 1, ∀ p K, Neutral K → rk (blockOf (Y.letter Q) p x ⊓ K) ≤ rk (blockOf (Y.letter P) p x ⊓ K) + ε

theorem exists_dense_letters : ∃ D : Option Cls × ℕ → Letter, ∀ x : Letter, ∀ h > 0, ∃ j, ∀ P : Problem, Near h ((D j).problem P) (x.problem P) := by
  obtain ⟨u, d⟩ := exists_dense_seq (G × (Fin 2 → Leg))
  let m (x : G × (Fin 2 → Leg)) : Member := ⟨x.1, x.2⟩
  have key (v : Member) {h} (p : 0 < h) : ∃ j, (m (u j) * v⁻¹).move < h := by
    refine d.exists_mem_open (s := {x | (m x * v⁻¹).move < h}) (isOpen_lt ?_ continuous_const) ⟨(v.g, v.leg), ?_⟩ <;>
      simp [m, Member.move, p]
    have c i : Continuous fun x : G × (Fin 2 → Leg) => ‖x.2 i * (v.leg i)⁻¹‖ := ((continuous_apply i).snd'.mul_const _).norm'
    exact (continuous_move.comp (continuous_fst.mul_const _)).add ((c 0).add (c 1))
  refine ⟨fun j => (j.1.map (⟨1, ·⟩), m (u j.2)), ?_⟩
  rintro ⟨_ | g, v⟩ h p
  · exact (key v p).elim fun j l => ⟨(none, j), fun P => (near_letter (P := P) none ..).mono l.le⟩
  refine (key (v * .translate g.g) p).elim fun j l => ⟨(some g.sheet, j), fun P => ?_⟩
  simpa [Letter.problem, Member.problem, mul_assoc] using (near_letter (P := P) (some ⟨1, g.sheet⟩) ..).mono l.le

namespace Model
variable (M : Model Y.toRules Ω) (h : Y.HasLimits) (late : IsUniformlyEventual Y.toRules)
include h late

theorem eventually_test {α : Type} [Finite α] (x : α → Letter) {ε} (pos : 0 < ε) : ∀ᶠ P in sequences (genericLimit 1), ∀ p K, M.base K →
    ∀ᶠ n in atTop, dist (rk (blockOf (Y.letter (P n)) p x ⊓ M.emb K)) (rk (blockOf M.letter p x ⊓ K)) ≤ ε := by
  have good {ξ} (p : 0 < ξ) := (GenericLegs.limit_pos 1).and (eventually_all.2 fun a => (h.ex 1 (x a)).eventually_le_const (lt_add_of_pos_right _ p))
  obtain ⟨ξ, a, up⟩ := late α x _ (half_pos pos)
  obtain ⟨η, b, low⟩ := h.le α ε pos
  have s : TopologicalSpace.IsSeparable ((fun P a => Y.letter P (x a)) '' {P | P.α = 0 ∧ ∀ a, Y.ex ((x a).problem P) ≤ Y.least (x a) + ξ}) := by
    refine (isSeparable_pi fun _ : α => TopologicalSpace.IsSeparable.iUnion fun e => isSeparable_range (Y.continuous (i := ⟨e⟩) 0)).mono (Set.image_subset_iff.2 fun P p a => ?_)
    have o : ((x a).problem P).α = 0 := by obtain ⟨_ | _, _⟩ := x a; exacts [p.1, rfl]
    exact Set.mem_iUnion.2 ⟨((x a).problem P).sheet, (((x a).problem P).B, ((x a).problem P).s, ((x a).problem P).w), by simp only [← o]; rfl⟩
  obtain ⟨D, sub, c, d⟩ := s.exists_countable_dense_subset
  have := c.to_subtype
  choose Q q e using fun v : D => sub v.2
  filter_upwards [eventually_sequences (good b), eventually_countable_forall.2 fun v => eventually_sequences (up _ (q v).1 (q v).2)] with P g u p K k
  obtain ⟨Z, z, l⟩ := ((good a).and ((M.moving 1 p x K k).eventually_lt_const (lt_add_of_pos_right _ (half_pos pos)))).exists
  obtain ⟨v, l, m⟩ := mem_closure_iff.1 (d ⟨Z, z, rfl⟩) _ (isOpen_lt (continuous_rk_blockOf continuous_id p (M.emb K)) continuous_const) l
  rw [← show _ = v from e ⟨v, m⟩] at l
  replace l : rk (blockOf (Y.letter (Q ⟨v, m⟩)) p x ⊓ M.emb K) < _ := l
  filter_upwards [g, u ⟨v, m⟩] with n g u
  have := low p x _ _ _ (M.neutral k) (M.moving 1 p x K k) g.1 g.2
  exact abs_sub_le_iff.2 ⟨by linarith [u p _ (M.neutral k)], by linarith⟩

theorem exists_problems : ∃ P : ℕ → Problem, (∀ᶠ n in atTop, (P n).α = 0 ∧ (P n).sheet = 0 ∧ (P n).s.cls = (P n).w.cls) ∧
    (∀ x : Letter, ∀ ξ > 0, ∀ᶠ n in atTop, Y.ex (x.problem (P n)) < Y.least x + ξ) ∧ TendsToType atTop (fun _ => M.emb) (fun n => Y.letter (P n)) M.letter := by
  obtain ⟨D, d⟩ := exists_dense_letters
  have c := Y.C_pos
  obtain ⟨P, o, e, t⟩ := ((eventually_sequences (principalLimit_spec 1)).and <| Eventually.filter_mono (sequences_mono _ principalLimit_le) <| (eventually_countable_forall.2 fun j : _ × ℕ =>
    eventually_sequences ((h.ex 1 (D j.1)).eventually_le_const (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := j.2))))).and <|
    eventually_countable_forall.2 fun j : (Σ n, Fin n → _) × ℕ => M.eventually_test h late (D ∘ j.1.2) (Nat.one_div_pos_of_nat (n := j.2))).exists
  refine ⟨P, o, fun x ξ pos => ?_, TendsToType.of_tracks (A := fun j => M.letter (D j)) (B := fun n j => Y.letter (P n) (D j)) ?_ fun x => .of_near fun ε pos => ?_⟩
  · obtain ⟨j, n⟩ := d x (ξ / 3 / Y.C) (by positivity)
    obtain ⟨i, l⟩ := exists_nat_one_div_lt (div_pos pos three_pos)
    have n P := abs_sub_le_iff.1 ((Y.ex_near (n P)).trans_eq (mul_div_cancel₀ _ c.ne'))
    have := le_of_tendsto ((h.ex 1 (D j)).sub (h.ex 1 x)) (.of_forall fun _ => (n _).1)
    filter_upwards [e (j, i)] with k e
    linarith [(n (P k)).2]
  · refine tendsToType_of_fin fun n p x K k => Metric.tendsto_nhds.2 fun ε pos => ?_
    obtain ⟨i, l⟩ := exists_nat_one_div_lt pos
    exact (t (⟨n, x⟩, i) p K k).mono fun _ e => e.trans_lt l
  obtain ⟨j, n⟩ := d x (ε ^ 2 / 2 / Y.C) (by positivity)
  have lt {r} (l : r ^ 2 ≤ Y.C * (ε ^ 2 / 2 / Y.C)) : r < ε := by rw [mul_div_cancel₀ _ c.ne'] at l; nlinarith
  exact ⟨_, _, .gen j, lt (M.dist_letter fun P _ => (n P).symm), .of_forall fun _ => lt (Y.dist_near (n _).symm)⟩

theorem exists_points : ∃ g : ℕ → G, (∀ m, ∀ ξ > 0, ∀ᶠ n in atTop, Y.least (some (g n), m) < ξ) ∧
    TendsToType atTop (fun _ => .refl M.const) (fun n m => M.letter (some (g n), m)) fun m => M.letter (none, m) := by
  obtain ⟨P, o, e, t⟩ := M.exists_problems h late
  let freeze n (x : Letter) : Letter := (some (x.1.getD ⟨(P n).point, 0⟩), x.2)
  have far n x (Q : Problem) : (freeze n x).problem Q = x.problem (.ofPoint (P n).point Q.s Q.w) := by obtain ⟨_ | _, _⟩ := x <;> rfl
  have here {n} (o : (P n).α = 0 ∧ (P n).sheet = 0 ∧ (P n).s.cls = (P n).w.cls) x : (freeze n x).problem (P n) = x.problem (P n) := by
    rw [far]; congr 1; simpa [o.2] using Problem.ofPoint_self o.1
  have least {n} (o : (P n).α = 0 ∧ (P n).sheet = 0 ∧ (P n).s.cls = (P n).w.cls) x : Y.least (freeze n x) ≤ Y.ex (x.problem (P n)) := here o x ▸ least_le o.1 _
  refine ⟨fun n => (P n).point, fun m ξ pos => ?_, ?_⟩
  · filter_upwards [o, e (none, m) ξ pos] with n o e
    exact (least o (none, m)).trans_lt (by simpa [h.least_moving] using e)
  have T : TendsToType atTop (fun _ => .refl M.base) (fun n x => M.letter (freeze n x)) M.letter := by
    refine fun α _ p x K k => Metric.tendsto_nhds.2 fun ε pos => ?_
    obtain ⟨ξ, a, le⟩ := h.le α _ (half_pos pos)
    filter_upwards [o, eventually_all.2 fun i => e (x i) ξ a, (t p x K k).eventually_lt_const (lt_add_of_pos_right _ (half_pos pos))] with n o e t
    have lim := M.moving 1 p (fun a => freeze n (x a)) K k
    have up := le p _ _ _ _ (M.neutral k) lim o.1 fun i => by
      rw [here o]; refine (e i).le.trans (add_le_add_left ?_ _)
      obtain ⟨_ | _, m⟩ := x i
      exacts [(h.least_moving m).trans_le (least_nonneg _), le_rfl]
    have low : rk (blockOf M.letter p x ⊓ K) ≤ _ := ge_of_tendsto (lim.add_const (ε / 2)) <| by
      filter_upwards [eventually_all.2 fun i => (h.ex 1 _).eventually_le_const ((least o _).trans_lt (e i))] with Q e
      simp only [blockOf, Rules.letter, far] at e ⊢
      exact le p x _ _ _ (M.neutral k) (M.moving 1 p x K k) rfl e
    simp only [blockOf, Rules.letter, here o, PartialFieldEmb.refl_apply] at up low t ⊢
    exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  intro α _ p m K k
  exact T.tendsto_rk (.inf (.sigma fun a => (Tracks.gen (none, m a)).copy (p a)) (T.tracks (x := fun _ => (PartialFieldEmb.refl M.const).toPPoint)
    (fun _ => ⟨SubField.le_adjoin .., fun _ => rfl⟩) (fun x => Tracks.gen (A := M.letter) (B := fun n x => M.letter (freeze n x)) (some x.1, x.2)) k))

end Model
end RankTwoForms.Generic
