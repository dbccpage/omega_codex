import Gln.GaussianModel.Varieties.Contraction.DeepModules
import Gln.GaussianModel.Varieties.Contraction.CubicCompositeVanishing
import Gln.GaussianModel.Varieties.Fibre.Generic.IntersectionNumber

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Filter Topology Module RamanujanBound Function Finset Local.Value GaussianCohomology GaussianFoundations.Laurent
open Jets (rlen)
open Finsupp (linearCombination)

attribute [local irreducible] Local.Value.eval Local.Value.map Local.Mod.tensAct Local.Value.sub Local.Value.part Local.Value.mark Germs.defect Layout.meet Ord.generic Ord.number

variable {A F R α J : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Fintype α] [Fintype J] {S : Blocks}
  {X : Variety A} [e : Embedded X S] [Jets.Base X] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {γ : Germs F R} {side : S.ι → Bool} (g : Good X γ side Weil.curve)

structure Good.Special where
  α : Type
  [fintype : Fintype α]
  (moved fixed : Problem S F α)
  isCycle : γ.IsCycle (moved ∪ fixed)
  tame : ∀ c ∈ moved ∪ fixed, ∀ a, c.2 a ∈ g.tame
  regular : ∀ᶠ b in atTop, ∀ t, γ.defectAt ((g.v t).scale side) (Prod.map (.turn (g.L t).conj) id '' (moved.map (g.move t) ∪ fixed)) b = 0
  dim_eq : ∀ᶠ b : ℕ in atTop, ∀ t, γ.dimAt ((g.v t).scale side) (Prod.map (.turn (g.L t).conj) id '' (moved.map (g.move t) ∪ fixed)) b = γ.dim (moved ∪ fixed) b

attribute [instance] Good.Special.fintype

variable {g} in
abbrev Good.Special.at (W : g.Special) (t : ℕ) : Problem S F W.α := Prod.map (.turn (g.L t).conj) id '' (W.moved.map (g.move t) ∪ W.fixed)

theorem degreeDefect_sec_pi_eq_defect {G : Local A} (L : Layout S G) {Λ : Type} [Ring Λ] [BigLength Λ] {Q : G.Value Λ} (N : ℤ → _) (b) :
    L.degreeDefect X ((L.sec X Q).pi α) N b = defect (fun j => (L.axis X Q (S.axis j)).compLeft α) N b := eq_defect (by simp)

theorem Shallow.eventually_tight (g : Shallow X γ side Weil.curve) {W : Problem S F α} (c : γ.IsCycle W) : ∀ᶠ b in atTop, ∀ V : Problem S g.lifts α, V.map g.germ = W → ∀ n, ∀ δ > 0,
    ∀ᶠ U : Problem .. in parts V, ∀ᶠ t in g.filter, (g.v t).Tight X (g.L t) (U.map (g.term t)) b n (fun a => γ.dim W (a + b : ℕ)) δ := by
  obtain ⟨a, c⟩ := c.exists_nat
  filter_upwards [eventually_forall_ge_atTop.2 S.eventually_divides, eventually_gt_atTop a] with b dvd high V eq n δ p
  subst eq
  have all {I : Type} {f : Filter I} {P} := ((Set.finite_lt_nat n).eventually_all (l := f) (p := P)).2
  refine (all fun i _ => ?_).mono fun _ => all
  filter_upwards [eventually_parts V, (g.tendsto_defect V (i + b : ℕ)).eventually_le_const ((c _ fun _ => Nat.cast_le.2 (by omega)).trans_lt (half_pos p)),
    Metric.tendsto_nhds.1 ((tendsto_map'_iff (f := (γ.dim · (i + b : ℕ))) |>.2 (γ.tendsto_dim_part (V.map g.germ) _)).comp (tendsto_image_parts _ V)) _ (half_pos p)] with U f x y
  filter_upwards [g.dim (b := i + b) f.1 (by omega) _ (half_pos p), g.defect f.1 (by omega) (dvd (i + b) le_add_self) _ (half_pos p)] with t u v Λ _ _ Q N f
  refine ⟨(abs_sub_le ..).trans ((add_le_add (u Q N f.kill f.whole f.fin.1) ?_).trans_eq ((add_mul ..).symm.trans (congrArg (· * _) (add_halves δ)))),
    (degreeDefect_sec_pi_eq_defect ..).trans_le ((v Q N f.kill f.whole f.fin.1).trans (mul_le_mul_of_nonneg_right ((add_le_add x le_rfl).trans_eq (add_halves δ)) realLength_nonneg))⟩
  rw [← sub_mul, abs_mul, abs_of_nonneg realLength_nonneg]; exact mul_le_mul_of_nonneg_right y.le realLength_nonneg

variable (X) in
theorem exists_rows (c : ℚ) : ∃ C, ∀ {v : Place A} (L : Layout S v.toLocal) {Λ : Type} [Ring Λ] [BigLength Λ] {Q : v.Value Λ} [FinLen Λ Q] (m : J → S.Mark) {f f' : J → α → v.Coef} {k : J → ℕ} {ε},
    (∀ j, rlen Λ Q - ε ≤ rlen Λ (Q.op (v.π ^ k j)).range ∧ rlen Λ (Q.op (v.π ^ k j) ∘ₗ Q.form (f' j) - Q.form (f j)).range ≤ ε) →
    letI N := L.sol X Q ⊤ (.range fun j => (m j, f j)) c; letI p := ((L.sec X Q).pi α).op (v.π ^ ∑ j, k j)
    rlen Λ ↥(N ⊓ p.ker) ≤ Fintype.card α * C * ε ∧ exc (N.map p) (L.sol X Q ⊤ (.range fun j => (m j, f' j)) c) ≤ C * ε := by
  obtain ⟨C, C0, top⟩ := ((eventually_ge_atTop 0).and (Layout.eventually_stable X c)).exists
  refine ⟨Fintype.card J * C, @fun v L Λ _ _ Q _ m f f' k ε h => ?_⟩
  have (N : Submodule Λ Q) : FinLen Λ N := .of_le (moduleLength_submodule_le _)
  have := (top L (Q := Q) (N := ⊤) fun _ _ => id).1
  have ev n l s : Q.eval l ((L.sec X Q).op (v.π ^ (n : ℕ)) s) = Q.op (v.π ^ n) (Q.eval l s) := (eval_op ..).trans (by rw [Central.shift])
  constructor
  · obtain ⟨_, le⟩ := top L (N := (Q.op (v.π ^ ∑ j, k j)).ker) fun o q (m : _ = _) => (op_comm (Central.comm _) q).trans (by rw [m, map_zero])
    have ker (s : Finset J) : rlen Λ (Q.op (v.π ^ ∑ j ∈ s, k j)).ker ≤ #s * ε := by
      induction s using Finset.cons_induction with
      | empty => exact (Fibre.realLength_bot (by simp [End.one_eq_id])).trans_le (by simp)
      | cons j s _ ih =>
        rw [sum_cons, pow_add, map_mul, card_cons, Nat.cast_succ, add_one_mul, rlen_eq_rlen_inf_ker_add_rlen_map _ (Q.op (v.π ^ ∑ j ∈ s, k j))]
        refine add_le_add ((realLength_mono inf_le_right).trans ih) ((realLength_mono (Submodule.map_comap_le _ (Q.op (v.π ^ k j)).ker)).trans ?_)
        have := (congrArg ENNReal.toReal (moduleLength_congr Submodule.topEquiv)).symm.trans (rlen_eq_rlen_inf_ker_add_rlen_map ⊤ (Q.op (v.π ^ k j)))
        rw [top_inf_eq, Submodule.map_top] at this
        exact (eq_sub_of_add_eq this.symm).trans_le (sub_le_comm.1 (h j).1)
    refine (realLength_mono (B := .pi .univ fun _ => L.top X Q (Q.op (v.π ^ ∑ j, k j)).ker c) ?_).trans ((realLength_pi _).trans_le ?_)
    · exact fun s m a u => ⟨Local.Value.mem_sub.2 fun l => (ev ..).symm.trans ((congrArg _ (congrFun m.2 a)).trans (map_zero _)), (m.1.1 a u).2⟩
    grw [le, ker]; exact le_of_eq (by simp; ring)
  let E j := Q.op (v.π ^ k j) ∘ₗ Q.form (f' j) - Q.form (f j)
  have st j := top L (N := (E j).range) fun o => Set.forall_mem_range.2 fun x => ⟨(Q.op (v.spare o) <| x ·), by
    have q f : Q.form f (Q.op (v.spare o) <| x ·) = Q.op (v.spare o) (Q.form f x) := by
      rw [form_apply, form_apply, map_sum]; exact sum_congr rfl fun a _ => op_comm (Local.coefs.spare _ o) _
    exact (congrArg₂ _ ((congrArg _ (q _)).trans (op_comm (Central.comm _) _)) (q _)).trans (map_sub ..).symm⟩
  have := fun j => (st j).1
  let D := LinearMap.pi fun j => (L.sec X Q).op (v.π ^ k j) ∘ₗ (L.sec X Q).form (f' j) - (L.sec X Q).form (f j)
  have (W : Problem S v.Coef α) : FinLen Λ (L.sol X Q ⊤ W c) := finLen_of_le (B := .pi .univ fun _ => L.top X Q ⊤ c) inf_le_left
  refine (lengthExcess_map_left ..).trans_le (sub_le_iff_le_add'.2 ((rlen_eq_rlen_inf_ker_add_rlen_map _ D).trans_le (add_le_add (realLength_mono fun s n => ⟨n.1, ?_⟩) ((realLength_mono (B := .pi .univ fun j => L.top X Q (E j).range c) ?_).trans ?_))))
  · refine mem_sol.2 ⟨fun a => Layout.whole_top (fun _ _ => id) c _ _ (n.1.1 a trivial), Set.forall_mem_range.2 fun j => ?_⟩
    obtain ⟨r, q⟩ := Nat.exists_eq_add_of_le' (single_le_sum (f := k) (by simp) (mem_univ j))
    refine Set.mem_of_eq_of_mem (.trans ?_ (congrArg _ (sub_eq_zero.1 (congrFun n.2 j)))) (Layout.whole_mark whole_bot _ (v.π ^ r) _ ((mem_sol.1 n.1).2 _ ⟨j, rfl⟩))
    rw [LinearMap.comp_apply, ← End.mul_apply, ← map_mul, ← pow_add, ← q, form_apply, form_apply, map_sum]
    exact sum_congr rfl fun a _ => (op_comm (Q := (L.sec X Q).toValue) (Central.comm _) _).symm
  · rintro _ ⟨s, n, rfl⟩ j -
    have w x {s} := Layout.whole_top (L := L) (X := X) (Q := Q) (N := ⊤) (fun _ _ => id) c x s
    have t f : (L.sec X Q).form f s ∈ L.top X Q ⊤ c := by rw [form_apply]; exact sum_mem fun a _ => w _ (n.1 a trivial)
    have form l f : Q.eval l ((L.sec X Q).form f s) = Q.form f (Q.eval l <| s ·) := by
      rw [form_apply, form_apply]; exact (map_sum ..).trans (sum_congr rfl fun a _ => (eval_op ..).trans (by rw [Local.coefs.shift]))
    exact ⟨Local.Value.mem_sub.2 fun l => ⟨_, ((map_sub ..).trans (congrArg₂ _ ((ev ..).trans (congrArg _ (form l _))) (form l _))).symm⟩, (sub_mem (w _ (t _)) (t _)).2⟩
  · exact (realLength_pi _).trans_le ((sum_le_card_nsmul _ _ _ fun j _ => (st j).2.trans (mul_le_mul_of_nonneg_left (h j).2 C0)).trans_eq (by simp [mul_assoc]))

theorem hom_central {G : Local A} {L : Layout S G} {Λ : Type} [Ring Λ] (M : G.Mod Λ (e.bounds L.u)) (z : G.O) [Central z] : M.Hom M (M.op z) :=
  ⟨fun _ => op_comm (Central.comm _), @fun 𝔣 _ _ _ a k q => by simpa only [Central.shift] using (M.act_shift a k z q).symm⟩

theorem tendsto_iterate {I N : Type} {l : Filter I} {k : Filter N} {f : I × N → ℝ} {g x} (a : Tendsto g l (𝓝 x)) (b : ∀ᶠ i in l, Tendsto (fun n => f (i, n)) k (𝓝 (g i))) :
    Tendsto f (l.curry k) (𝓝 x) := tendsto_nhds.2 fun _ o m => (b.and (a (o.mem_nhds m))).mono fun _ h => h.1 (o.mem_nhds h.2)

theorem eventually_both {I N : Type} {l : Filter I} {k : Filter N} {p : I → Prop} {q : N → Prop} (a : ∀ᶠ i in l, p i) (b : ∀ᶠ n in k, q n) : ∀ᶠ x in l.curry k, p x.1 ∧ q x.2 :=
  a.mono fun _ h => b.mono fun _ => .intro h

abbrev holds {I : Type} {l : Filter I} {p : I → Prop} (_ : ∀ᶠ i in l, p i) := p

open Fibre Generic in
variable (γ) in
theorem tendsto_dimAt_parts {s : S.ι → ℕ} (pos : ∀ k, 0 < s k) (W : Problem S F α) (b : ℕ) : Tendsto (γ.dimAt s · b) (parts W) (𝓝 (γ.dimAt s W b)) := by
  have k (W : Problem S F α) : γ.dimAt s W b = γ.dim (stretch (s ·) W) (fun k => b * s k) / S.vol (s ·) := congrArg (· / _) <| .trans (congrArg (γ.limit · W) <| funext₂ fun W u =>
    congrArg (fun V : Submodule .. => rdim R V) (congr (sol_stretch (r := (s ·)) (u := u) (v := s * u) (by simp) W).symm (funext (g := fun k => ⌈(b * s k * u k : ℝ)⌉) fun k => by
      rw [mul_assoc]; exact mod_cast (Int.ceil_natCast (R := ℝ) (b * (s k * u k))).symm))) 
    (limit_stretch (γ := γ) (W := W) (Problem.tame_size fun k => b * s k) (s ·) :)
  simp only [k]; exact ((tendsto_map'_iff (f := (γ.dim · _)) |>.2 (γ.tendsto_dim_part ..)).comp (tendsto_image_parts _ W)).div_const _

open Fibre Generic in
variable (γ) in
theorem tendsto_defectAt_parts {s : S.ι → ℕ} (pos : ∀ k, 0 < s k) (W : Problem S F α) (b) : Tendsto (γ.defectAt s · b) (parts W) (𝓝 (γ.defectAt s W b)) := by
  simp only [defectAt_eq pos]; exact ((tendsto_map'_iff (f := γ.limit _) |>.2 (γ.tendsto_limit_part (tame_flaw_of_pos pos _) _)).comp (tendsto_image_parts _ W)).div_const _

theorem Place.Near.shift {v : Place A} {ε η x y} {f : ∀ {Λ : Type} [Ring Λ] [BigLength Λ] (Q : v.Value Λ), Submodule Λ Q → ℝ}
    (h : v.Near ε x f) (l : ε + |x - y| ≤ η) : v.Near η y f := @fun Λ _ _ Q N a b c => by
  have : 0 ≤ rlen Λ N := realLength_nonneg
  grw [abs_sub_le _ (x * rlen Λ N), h Q N a b c, ← sub_mul, abs_mul, abs_of_nonneg this, ← add_mul, l]

variable (X) in
theorem exists_fills (w : ℕ) {B} (B0 : 0 ≤ B) (σ) : ∃ K, ∀ {v : Place A} {L : Layout S v.toLocal} {μ : L.Func X} {b δ} {α : Type} [Fintype α] {U : Problem S v.Coef α} {D},
    δ ∈ Set.Icc 0 1 → L.Adds X μ v.π ((range (w + S.width + 2)).map (addRightEmbedding b)) B δ → v.Tight X L U b (w + 2 * S.width + 3) D δ →
    ∀ {Λ : Type} [Ring Λ] [BigLength Λ] {Q : v.Value Λ} {P N}, Q.Fine v.π P → L.Graded X v.π ((L.sec X Q).pi α) N → (∀ a < w + 2 * S.width + 3, D a ≤ σ ∧
      N (a + b : ℕ) ≤ L.sol X Q P U (a + b : ℕ) ∧ (D a - δ) * rlen Λ P ≤ rlen Λ (N (a + b : ℕ)) ∧ L.degreeDefect X _ (N ·) (a + b : ℕ) ≤ δ * rlen Λ P) →
    |μ _ N - μ ((L.sec X Q).pi α) (L.sol X Q P U)| ≤ K * δ * rlen Λ P := by
  refine ⟨(w + S.width + 2 : ℕ) * (B * (4 + 3 * 2 ^ (S.width + 1)) * 2 + (3 * (σ + 1) + 2)), @fun v L μ b δ α _ U D ⟨δ0, δ1⟩ t tight Λ _ _ Q P N f gr h => ?_⟩
  have p : 0 ≤ rlen Λ P := realLength_nonneg
  have q := mul_nonneg δ0 p
  have sol := Place.graded_sol (L := L) (X := X) f U
  have := gr.fin; have := sol.fin
  have up a l := le_of_abs_le (tight a l f).1
  refine (t.near (f := .id) (δ := 2 * δ * rlen Λ P) (σ := (σ + 1) * rlen Λ P) B0 δ0 gr sol ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ (forall_mem_map.2 fun a l => ?_)).trans ?_
  · rw [mem_range] at l; rw [addRightEmbedding_apply]
    obtain ⟨x, y, -, z⟩ := h a (by omega)
    refine ⟨z.trans (by linarith only [q]), (realLength_mono y).trans ((sub_le_iff_le_add'.1 (up a (by omega))).trans (by grw [x, δ1, add_mul])), fun i k => ?_⟩
    obtain ⟨-, x, y, -⟩ := h (a + i) (by omega)
    rw [add_right_comm, far_eq, Fibre.realLength_bot (inf_le_right.trans LinearMap.ker_id.le), Submodule.comap_id, inf_eq_left.2 x]
    exact ⟨by linear_combination up (a + i) (by omega) + y, by linarith only [q]⟩
  · rw [card_map, card_range]; linear_combination (2 * (w + S.width + 2 : ℕ) : ℝ) * mul_le_of_le_one_right q δ1

def Shallow.CountsOn (g : Shallow X γ side Weil.curve) (μ : ∀ t, (g.L t).Func X) (V : Problem S g.lifts α) (x : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ U : Problem .. in parts V,
  ∀ᶠ t in g.filter, (g.v t).Near ε (x t) fun Q N => μ t (((g.L t).sec X Q).pi α) ((g.L t).sol X Q N (U.map (g.term t)))

namespace Good

theorem eventually_fine (t n) : ∀ᶠ k : ℕ in atTop, (g.deep t n).Fine ((g.v t).π ^ (k + 1)) ⊤ := have ⟨k, z⟩ := g.torsion t n; (eventually_ge_atTop k).mono fun _ l =>
  ⟨fun _ _ => id, fun _ _ => by rw [map_pow] at z ⊢; rw [pow_eq_zero_of_le (by omega) z]; rfl, ⟨by simp [g.moduleLength_deep]⟩⟩

theorem rlen_top_deep_eq_one (t n) : rlen (g.Λ t n) (⊤ : Submodule (g.Λ t n) (g.deep t n)) = 1 := congrArg ENNReal.toReal ((moduleLength_congr Submodule.topEquiv).trans (g.moduleLength_deep t n))

variable [Nonempty S.ι] [Flat A Qbar] [Transfer.Rational A]

def Rounds (w d : ℕ) (B : ℝ) (t : ℕ) (G : Ord X →₀ ℝ) : Prop := ∀ ε > 0, ∃ H, ∀ k : ℕ, ∃ μ : (g.L t).Func X, (g.L t).IsTest X μ ((g.v t).π ^ (k + 1)) w B ε ∧
  (g.L t).Follows X μ ((g.v t).π ^ (k + 1)) w d G ε H ∧
    ∀ {α : Type} [Fintype α] {U : Problem S _ α} (b), U.Finite → (g.v t).NearlyProportionalToLength fun Q N => Layout.Func.twist μ b (((g.L t).sec X Q).pi α) ((g.L t).sol X Q N U)

namespace Special
variable {g} (W : g.Special)

def taggedConditions : Set (Bool × S.Mark × (W.α → F)) := (true, ·) '' W.moved ∪ (false, ·) '' W.fixed

def place (t : ℕ) (c : Bool × S.Mark × (W.α → F)) := (c.2.1, if c.1 then g.move t ∘ c.2.2 else c.2.2)

theorem image_place (t) : W.place t '' W.taggedConditions = W.moved.map (g.move t) ∪ W.fixed := by simp [taggedConditions, place, Set.image_union, Set.image_image]; rfl

abbrev deep (t n U) := (g.L t).sol X (g.deep t n) ⊤ (Prod.map id (g.row t n) '' (W.place t '' U))

theorem eventually_deep (mov : ∀ k, S.moving k) : ∀ᶠ b : ℕ in atTop, ∀ t, letI l := (parts W.taggedConditions).curry atTop
    Tendsto (fun p => rlen (g.Λ t p.2) (W.deep t p.2 p.1 b)) l (𝓝 (γ.dim (W.moved ∪ W.fixed) b)) ∧
    Tendsto (fun p => (g.L t).degreeDefect X (((g.L t).sec X _).pi W.α) (W.deep t p.2 p.1 ·) b) l (𝓝 0) ∧ ∀ {E : Ord X} {a}, (∀ d ∈ E.word, 0 < d) → a ≤ b →
      E.Cut ((g.v t).scale side) a → E.Regular ((g.v t).scale side) a →
      Tendsto (fun p => (g.L t).meet X _ (W.deep t p.2 p.1 b) b E) l (𝓝 (E.generic ((g.v t).scale side) γ (W.at t) b)) := by
  classical
  filter_upwards [W.regular, W.dim_eq, eventually_gt_atTop 0, S.eventually_divides] with b reg dim pos dvd t
  have im := (tendsto_image_parts (Prod.map (Blocks.Mark.turn (g.L t).conj) id) _).comp (tendsto_image_parts (W.place t) W.taggedConditions)
  rw [image_place] at im
  have ok : ∀ᶠ U in parts W.taggedConditions, (W.place t '' U).Finite ∧ ∀ c ∈ W.place t '' U, ∀ a, c.2 a ∈ g.tame := (eventually_parts _).mono fun U h => ⟨h.1.image _, fun c m a => by
    obtain ⟨c, k, rfl⟩ | k := (W.image_place t).le (Set.image_mono h.2 m); exacts [g.move_tame t (W.tame c (.inl k) a), W.tame c (.inr k) a]⟩
  refine ⟨?_, tendsto_order.2 ⟨fun _ l => .of_forall fun p => l.trans_le ?_, fun ε p => ?_⟩, fun {E a} pw l cut r => ?_⟩
  · rw [← dim t]
    refine tendsto_iterate ((tendsto_dimAt_parts γ (g.scale_pos t) _ b).comp im) (ok.mono fun U h => ?_)
    have := g.dim_deep t X (b := fun _ => b) (by simpa) (g.isUnitLayout_at_each_place t) h.1 h.2 fun _ => pos
    refine Tendsto.congr (fun n => ?_) this
    refine congrArg (fun N => rlen (g.Λ t n) (((g.L t).sec X (g.deep t n)).sol ((g.L t).mark X _ ⊥) (Prod.map id (g.row t n) '' (W.place t '' U)) N)) ?_
    exact ((Transfer.top_eq X (g.L t) _ ⊤ b).trans (inf_eq_right.2 fun _ _ => Local.Value.mem_sub.2 fun _ => trivial)).symm
  · exact (Place.graded_sol (L := g.L t) (X := X) (g.eventually_fine t p.2).exists.choose_spec _).degreeDefect_nonneg _
  swap
  · have := (E.tendsto_generic (b := b) γ (g.scale_pos t) (W.at t)).comp im
    refine tendsto_iterate this (ok.mono fun U h => ?_)
    exact (g.tendsto_meet (E := E) (b := b) mov t (List.forall_mem_cons.2 ⟨pos, pw⟩) (cut.fits l) ((g.L t).splits r (fun i => ⟨_, (g.v t).pos i, g.units_eq mov t i⟩) (by omega)) h.1 h.2 :)
  refine (ok.and (((tendsto_defectAt_parts γ (g.scale_pos t) _ b).comp im).eventually_lt_const ((reg t).trans_lt (half_pos p)))).mono fun U h => ?_
  exact (g.defect_deep t h.1.1 h.1.2 pos dvd _ (half_pos p)).mono fun n l => (degreeDefect_sec_pi_eq_defect ..).trans_lt (l.trans_lt ((add_lt_add_of_lt_of_le h.2 le_rfl).trans_eq (add_halves ε)))

theorem exists_lift : ∃ σ : _ → S.Mark × (W.α → g.lifts), Problem.map g.germ (σ '' W.taggedConditions) = W.moved ∪ W.fixed ∧ ∀ U ⊆ W.taggedConditions, U.Finite → ∀ m, ∀ δ > 0,
    ∀ᶠ t in g.filter, ∀ᶠ n in atTop, ∃ k : ℕ, letI p := (((g.L t).sec X (g.deep t n)).pi W.α).op ((g.v t).π ^ k); ∀ c : ℕ, c < m →
      rlen (g.Λ t n) ↥(W.deep t n U c ⊓ p.ker) ≤ δ ∧ exc ((W.deep t n U c).map p) ((g.L t).sol X _ ⊤ (Problem.map (g.term t) (σ '' U)) c) ≤ δ := by
  have im : Prod.snd '' W.taggedConditions = W.moved ∪ W.fixed := by simp [taggedConditions, Set.image_union, Set.image_image]
  choose! σ germ near using fun c (m : c ∈ W.taggedConditions) => g.exists_near c.2.2 c.1 (W.tame _ (im.le ⟨c, m, rfl⟩))
  refine ⟨fun c => (c.2.1, σ c), (Set.image_image ..).trans (.trans (Set.image_congr fun c m => by exact Prod.ext rfl (funext (germ c m))) im), fun U sub fin m δ p => ?_⟩
  have := fin.fintype
  choose C rows using fun c : ℕ => exists_rows (J := U) (α := W.α) X c
  have small (x : ℝ) := ((continuous_const_mul x).tendsto' 0 0 (mul_zero x)).eventually_le_const p
  obtain ⟨ε, p, le⟩ := ((eventually_mem_nhdsWithin (s := .Ioi 0)).and (((Set.finite_lt_nat m).eventually_all.2 fun c _ =>
    (small (Fintype.card W.α * C c)).and (small (C c))).filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [eventually_all.2 fun c : U => near c (sub c.2) ε p] with t h
  filter_upwards [eventually_all.2 h] with n h
  have : FinLen (g.Λ t n) (g.deep t n) := ⟨by simp [g.moduleLength_deep]⟩
  rw [← show rlen (g.Λ t n) (g.deep t n) = 1 from congrArg ENNReal.toReal (g.moduleLength_deep t n)] at h
  choose k h using h
  refine ⟨∑ j, k j, fun c l => ?_⟩
  rw [deep, Problem.map, Set.image_image, Set.image_image, Set.image_eq_range, Set.image_eq_range]
  exact (rows c (g.L t) (·.1.2.1) h).imp (le c l).1.trans' (le c l).2.trans'

end Special

set_option maxHeartbeats 800000 in
theorem eventually_special (mov : ∀ k, S.moving k) (top : ↑g.filter ≤ (atTop : Filter ℕ)) (W : J → g.Special) : ∀ᶠ b : ℕ in atTop, ∀ {w d B a} {G : ℕ → Ord X →₀ ℝ}, 0 < B → a ≤ d + b →
    (∀ t, g.Rounds w d B t (G t) ∧ ∀ E ∈ (G t).support, (∀ d ∈ E.word, 0 < d) ∧ E.Cut ((g.v t).scale side) a ∧ E.Regular ((g.v t).scale side) a) →
    ∃ μ : ∀ t, (g.L t).Func X, (∀ t : ℕ, ∃ (k : ℕ) (H : ℝ), (g.L t).IsTest X (μ t) ((g.v t).π ^ (k + 1)) w B (1 / (t + 1)) ∧
      (g.L t).Follows X (μ t) ((g.v t).π ^ (k + 1)) w d (G t) (1 / (t + 1)) H) ∧ ∀ j, ∃ V : Problem S g.lifts _, V.map g.germ = (W j).moved ∪ (W j).fixed ∧
        g.CountsOn (fun t => Layout.Func.twist (μ t) b) V fun t => linearCombination ℝ (fun E : Ord X => E.generic ((g.v t).scale side) γ ((W j).at t) (d + b)) (G t) := by
  filter_upwards [eventually_all.2 fun j => eventually_forall_ge_atTop.2 ((W j).eventually_deep mov), eventually_all.2 fun j => g.eventually_tight (W j).isCycle]
    with b deep tight w d B a G B0 high h
  choose σ germ near using (W · |>.exists_lift)
  let n := w + 2 * S.width + 3
  have pos (t : ℕ) : (0 : ℝ) < 1 / (t + 1) := by positivity
  replace tight j (m : ℕ) := tight j _ (germ j) n _ (pos m)
  choose U hU tU using fun j m => ((eventually_parts _).and ((tendsto_image_parts (σ j) _).eventually (tight j m))).exists
  obtain ⟨D, D0, dims⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun j => (Set.finite_lt_nat n).eventually_all.2 fun a _ =>
    eventually_ge_atTop (γ.dim ((W j).moved ∪ (W j).fixed) (a + b : ℕ)))).exists
  obtain ⟨K, close⟩ := Place.exists_deep X w B0.le D0
  have near j m := (tU j m).and (near j _ (hU j m).2 (hU j m).1 (n + b) _ (pos m))
  have main (t : ℕ) : ∃ μ : (g.L t).Func X, (∃ (k : ℕ) (H : ℝ), (g.L t).IsTest X μ ((g.v t).π ^ (k + 1)) w B (1 / (t + 1)) ∧ (g.L t).Follows X μ ((g.v t).π ^ (k + 1)) w d (G t) (1 / (t + 1)) H) ∧
      ∀ j, ∀ m ≤ t, holds (near j m) t → ∃ x, |x - linearCombination ℝ (fun E : Ord X => E.generic ((g.v t).scale side) γ ((W j).at t) (d + b)) (G t)| ≤
        (∑ i ∈ range (w + S.width + 2), γ.dim ((W j).moved ∪ (W j).fixed) (i + b : ℕ) + 1) * (1 / (t + 1)) ∧ (g.v t).Near (K * (1 / (m + 1))) x fun Q P =>
          Layout.Func.twist μ b (((g.L t).sec X Q).pi _) ((g.L t).sol X Q P (Problem.map (g.term t) (σ j '' U j m))) := by
    obtain ⟨H, round⟩ := (h t).1 _ (pos t)
    have lim j i := deep j (i + b) le_add_self t
    have err j := ((((tendsto_finsetSum (range (w + S.width + 2)) fun i _ => (lim j i).1).const_mul (1 / (t + 1 : ℝ))).add
      ((tendsto_finsetSum (range (w + 1)) fun i _ => (lim j i).2.1).const_mul H)).add (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_finsetSum (G t).support fun E m =>
        have k := (h t).2 E m; ((lim j d).2.2 k.1 high k.2.1 k.2.2).const_mul (G t E)))).eventually_le_const
          (u := (∑ i ∈ range (w + S.width + 2), γ.dim ((W j).moved ∪ (W j).fixed) (i + b : ℕ) + 1) * (1 / (t + 1))) (by rw [sum_const_zero]; linarith only [pos t])
    have rows j := (Set.finite_le_nat t).eventually_all.2 fun m _ => eventually_imp_distrib_left.2 fun k : holds (near j m) t =>
      eventually_both ((hU j m).1.eventually_all.2 fun _ n => eventually_mem_parts ((hU j m).2 n)) k.2
    choose p err rows small using fun j => ((err j).and ((rows j).and ((Set.finite_lt_nat n).eventually_all.2 fun i _ =>
      (Metric.tendsto_nhds.1 (lim j i).1 _ (pos t)).and ((lim j i).2.1.eventually_le_const (pos t))))).exists
    obtain ⟨k, fine⟩ := (eventually_all.2 fun j => g.eventually_fine t (p j).2).exists
    obtain ⟨μ, test, follows, settles⟩ := round k
    refine ⟨μ, ⟨k, H, test, follows⟩, fun j m l ok => ?_⟩
    have gr U := Place.graded_sol (L := g.L t) (X := X) (α := (W j).α) (fine j) U
    have := fun U => (gr U).fin
    have le : (1 / (t + 1) : ℝ) ≤ 1 / (m + 1) := by gcongr
    obtain ⟨sub, r, rows⟩ := rows j m l ok
    replace sub c : (W j).deep t (p j).2 (p j).1 c ≤ (W j).deep t _ (U j m) c := inf_le_inf_left _ (biInf_mono (Set.image_mono (Set.image_mono sub)))
    refine ⟨_, (abs_sub_le ..).trans ((add_le_add ((follows b (fine j) (gr _) fun _ => inf_le_left).trans_eq ?_) le_rfl).trans (err j)),
      close ⟨(pos m).le, div_le_one_of_le₀ (by simp) (by positivity)⟩ (test.mono le) (settles b (((hU j m).1.image _).image _)) ok.1 (fine j) (g.rlen_top_deep_eq_one ..) (gr _)
        (hom_central _ ((g.v t).π ^ r)) fun i l => have k := rows (i + b) (by omega); ⟨dims j i l, (small j i l).1.le.trans le, (small j i l).2.trans le,
          (realLength_mono (inf_le_inf_right _ (sub _))).trans k.1, (lengthExcess_mono (Submodule.map_mono (sub _)) le_rfl).trans k.2⟩⟩
    exact congrArg (_ * · + _) (sum_congr rfl fun i _ => by rw [Nat.cast_add])
  choose μ spec main using main
  refine ⟨μ, spec, fun j => ⟨_, germ j, fun ε p => ?_⟩⟩
  obtain ⟨K', fills⟩ := exists_fills X w B0.le D
  have zero (x : ℝ) := (mul_zero x ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul x).eventually_le_const (half_pos p)
  obtain ⟨m, x⟩ := (zero (K' + K)).exists
  filter_upwards [tight j m, ((hU j m).1.image (σ j)).eventually_all.2 fun _ n => eventually_mem_parts (Set.image_mono (hU j m).2 n)] with V tV sub
  filter_upwards [tV, near j m, top (eventually_ge_atTop m), top (zero _)] with t tV ok (l : m ≤ t) y
  obtain ⟨r, a, near⟩ := main t j m l ok
  obtain ⟨k, -, test, -⟩ := spec t
  refine Place.Near.shift (f := fun Q N => Layout.Func.twist (μ t) b (((g.L t).sec X Q).pi (W j).α) ((g.L t).sol X Q N (Problem.map (g.term t) V)))
    (@fun Λ _ _ Q N kill wh fin => ?_) ((add_le_add x (a.trans y)).trans_eq (add_halves ε))
  have f : Q.Fine _ N := ⟨wh, kill, ⟨fin⟩⟩
  rw [add_mul, add_mul]
  exact (abs_sub_le ..).trans (add_le_add (fills ⟨(pos m).le, div_le_one_of_le₀ (by simp) (by positivity)⟩ (((test.mono (by gcongr)).adds B0.le (pos m).le).twist b) ok.1 f
    (Place.graded_sol f _) fun i l => ⟨dims j i l, inf_le_inf_left _ (biInf_mono (Set.image_mono sub)), by linear_combination (abs_le.1 (tV i l f).1).1, (tV i l f).2⟩) (near Q N kill wh fin))

end Good
end GaussianVarieties.Contract
