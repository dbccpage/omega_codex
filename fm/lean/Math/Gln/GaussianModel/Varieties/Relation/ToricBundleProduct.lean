import Gln.GaussianModel.Varieties.Relation.SplitToricComplex
import Gln.GaussianModel.Varieties.Relation.TestValue

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked TensorProduct MulOpposite
open GaussianFoundations (Site)
open RamanujanBound (IsHard copyAlong)
open Heart (Stage Toric toric)
open FormsAsCovers.Hall.Angles.Values (copy_copy)
open Fintype (card)
variable {S : Blocks} {F R J α ι κ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype ι] [Fintype κ]

namespace Omega

def od : Site ↪ Site := .trans .inl Angles.Exact.halves.toEmbedding
def ev : Site ↪ Site := .trans .inr Angles.Exact.halves.toEmbedding

@[simp] theorem od_ne_ev (s t) : od s ≠ ev t := by simp [od, ev]
@[simp] theorem ev_ne (s t) : ev s ≠ od t := (od_ne_ev t s).symm

def merge (a b : Site ↪ Site) (h : ∀ s t, a s ≠ b t := by simp) : Site ↪ Site := Angles.Exact.halves.symm.toEmbedding.trans ⟨Sum.elim a b, a.2.sumElim b.2 h⟩

theorem forall_merge {a b h} {p : Site → Prop} (x : ∀ s, p (a s)) (y : ∀ s, p (b s)) (s) : p (merge a b h s) := by
  obtain ⟨s | s, rfl⟩ := Angles.Exact.halves.surjective s <;> simp [merge, x, y]

section
omit [Algebra Qbar R]
theorem copyAlong_od (c : R) : copyAlong od c = odds c := rfl
theorem copy_ev (c : R) : copyAlong ev c = evens c := rfl
theorem copyAlong_merge_odds (a b h) (c : R) : copyAlong (merge a b h) (odds c) = copyAlong a c := by rw [odds, copy_copy]; congr 2; ext; simp [merge]
theorem merge_evens (a b h) (c : R) : copyAlong (merge a b h) (evens c) = copyAlong b c := by rw [evens, copy_copy]; congr 2; ext; simp [merge]
end

variable (R) in
abbrev copy (e : Site ↪ Site) : R →ₐ[Qbar] R := ⟨copyAlong e, RamanujanBound.copyAlong_algebraMap⟩

variable (S R) in
abbrev stage (n : ℕ) : Stage R S.width := ⟨turn _ n, copy R (merge od (od.trans ev))⟩

abbrev spare : R →+* R := copyAlong (ev.trans ev)

variable {n : ℕ} {P : Problem S R α} {d : ℤ} {g : S.ι → ℤ}

theorem stage_ρ (c) : (stage S R n).ρ c = odds c := copyAlong_merge_odds ..
theorem stage_κ (c) : (stage S R n).κ c = evens (odds c) := (merge_evens ..).trans (copy_copy ..).symm

theorem commute_spare (c x : R) : Commute (spare c) (copy R (merge od (od.trans ev)) x) :=
  ((RamanujanBound.lies_copyAlong _ c).apart (RamanujanBound.lies_copyAlong _ x) (Set.disjoint_range_iff.2 fun s => forall_merge (p := (_ ≠ ·)) (by simp) (by simp))).commute

omit [Algebra Qbar R] in
theorem spare_eq (c : R) : spare c = evens (evens c) := (copy_copy ..).symm

omit [Fintype α] [Fintype κ] in
theorem mul_mem_cross {X : Submodule R (α → R ⊗[Qbar] S.Ring)} {c : R} (h : ∀ v ∈ X, (v · * c ⊗ₜ 1) ∈ X) {r} (m : r ∈ cross (rows S R κ g) X) :
    (r · · * c ⊗ₜ 1) ∈ cross (rows S R κ g) X := mem_cross.2 ⟨fun a k t => mul_mem _ ((mem_cross.1 m).1 a k t), fun k => h _ ((mem_cross.1 m).2 k)⟩

omit [Fintype κ] in
theorem mul_mem_top {c : R} (a : ∀ w ∈ P, ∀ a, Commute c (spare (w.2 a))) (b : ∀ x, Commute c (evens (odds x))) {f : Matrix ι κ _} {r} :
    letI A := free ι (stage S R n) n (solutions n spare P) d ⊓ (turned α _ n f).ker; r ∈ A → (r · · * c ⊗ₜ 1) ∈ A := fun m =>
  ⟨mul_mem_cross (fun _ => mul_mem_solutions a 1) m.1, funext fun a => (pulled_mul n (fun x => stage_κ (S := S) x ▸ b x) 1 f (r a)).trans
    (funext fun k => mul_eq_zero_of_left (congrFun₂ m.2 a k) _)⟩

variable (n P d) in
def sheaf (f : Matrix ι κ (Toric R S.width)) : Marked R R S.Spot (α → ι × (stage S R n).μ → R ⊗[Qbar] S.Ring) :=
  (((((S.marked R (S.units n)).reindex (·.mark)).along odds).pi _).pi α).restrict (free ι _ n (solutions n spare P) d ⊓ (turned α _ n f).ker) fun _ _ =>
    mul_mem_top (fun _ _ _ => spare_eq (R := R) _ ▸ commute_halves ..) fun _ => commute_halves ..

variable {f : Matrix ι κ (Toric R S.width)}

instance : FinDim R (sheaf n P d f).top := finDim_inf

omit [Fintype κ] in
theorem sheaf_act (c r) : (sheaf n P d f).act c r = (r · · * odds c.unop ⊗ₜ 1) := rfl

omit [Fintype κ] in
theorem sheaf_mark {p r} : r ∈ (sheaf n P d f).mark p ↔ ∀ a k, r a k ∈ (S.marked R (S.units n)).mark p.mark := ⟨fun h a k => h a trivial k trivial, fun h a _ k _ => h a k⟩

variable (α) in
def each (Z : Submodule R (Unit → R ⊗[Qbar] S.Ring)) : Submodule R (α → R ⊗[Qbar] S.Ring) := ⨅ a, Z.comap (.funLeft R _ fun _ => a)

variable (n P) in
def both (s : Finset S.Spot) (v : Option S.Spot → R) := solutions n spare P ⊓ each α (solutions n odds (piece (·.mark) s v))

omit [Fintype κ] in
theorem solve_sheaf (pos : 0 < n) (s v) : (sheaf n P d f).solve s v = free ι _ n (both n P s v) d ⊓ (turned α _ n f).ker := by
  ext r
  have key : (∀ j ∈ s.insertNone, (sheaf n P d f).act (op (v j)) r ∈ (sheaf n P d f).cond j) ↔ ∀ k, (r · k) ∈ each α (solutions n odds (piece (·.mark) s v)) := by
    simp only [each, Submodule.mem_iInf, Submodule.mem_comap, mem_solutions, piece, Conds.problem, Conds.ofTuple, Set.forall_mem_image]
    refine .trans (forall₂_congr fun j _ => ?_) (forall₂_comm (κ₂ := fun _ => α))
    rw [forall_comm]; cases j <;> simp [sheaf_act, sheaf_mark, funext_iff, Blocks.Mark.map_zero (S.units_pos pos), -Prod.forall]
  rw [mem_solve, key]; simp only [sheaf, restrict, both, Submodule.mem_inf, mem_cross, forall_and]; tauto

theorem mul_mem_both {c : R} (a : ∀ w ∈ P, ∀ a, Commute (evens c) (spare (w.2 a))) {s w} (f : S.Ring) (v) (m : v ∈ both n P s w) : (v · * evens c ⊗ₜ f) ∈ both n P s w :=
  ⟨mul_mem_solutions a f m.1, (Submodule.mem_iInf _).2 fun k => mul_mem_solutions (fun _ _ _ => (commute_halves ..).symm) f ((Submodule.mem_iInf _).1 m.2 k)⟩

theorem closed_spare (c) (f : S.Ring) : ∀ v ∈ solutions n spare P, (v · * (stage S R n).κ c ⊗ₜ f) ∈ solutions n spare P := fun _ =>
  mul_mem_solutions (fun _ _ _ => by rw [stage_κ, spare_eq]; exact (commute_halves ..).map evens) f

theorem mul_mem_mark {u m v} (h : v ∈ (S.marked R u).mark m) (w) : v * w ∈ (S.marked R u).mark m := by
  induction w with
  | add _ _ a b => rw [mul_add]; exact add_mem a b
  | tmul c f =>
    rw [show c ⊗ₜ[Qbar] f = 1 ⊗ₜ f * c ⊗ₜ 1 by simp, ← mul_assoc]
    exact mul_mem _ (mem_baseChange.2 fun l => (slice_mul l _ f).symm ▸ Ideal.mul_mem_right _ _ (mem_baseChange.1 h l))

theorem closed_both {s w} (c) (f : S.Ring) : ∀ v ∈ both n P s w, (v · * (stage S R n).κ c ⊗ₜ f) ∈ both n P s w := by
  rw [stage_κ]; exact mul_mem_both (fun _ _ _ => by rw [spare_eq]; exact (commute_halves ..).map evens) f

theorem excess_cross₂ {X Z : Submodule R (α → R ⊗[Qbar] S.Ring)} {B} (l : B ≤ cross (rows S R κ g) X) : exc B (cross ⊤ Z) ≤ card κ * exc (rows S R α g ⊓ X) Z := by
  have := finDim_of_le l
  rw [show cross (κ := κ) ⊤ Z = ⨅ k ∈ Finset.univ, Z.comap ((LinearMap.proj k).compLeft α) by simp [cross]]
  exact (excess_iInf_le₂ ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => excess_map_eq_excess_comap.ge.trans (excess_mono₄ (A := rows S R α g ⊓ X)
    (Submodule.map_le_iff_le_comap.2 fun r m => ⟨fun a t => (mem_cross.1 (l m)).1 a k t, (mem_cross.1 (l m)).2 k⟩) le_rfl)).trans (by simp))

end Omega

namespace Germs
open Omega
variable (γ : Germs F R) {W V : Problem S F α} {P : ℕ → Problem S R α}

def Tight (W : Problem S F α) (P : ℕ → Problem S R α) : Prop := (∀ i, (P i).Finite) ∧ ∃ Q, γ.Approx Q W ∧ ∀ a, ∀ ε > 0, ∀ᶠ k in γ.both S,
  Q k ⊆ P k.2 ∧ exc ((Q k).sol (γ.un S k.2) (γ.round a k.2)) ((P k.2).sol (γ.un S k.2) (γ.round a k.2)) ≤ ε * S.volume (γ.n k.2)

variable (S) in
abbrev scale (i : ℕ) : ℝ := card (turn S.width (γ.n i)).μ * S.volume (γ.n i)

variable (S) in
theorem scale_pos (i) : 0 < γ.scale S i := mul_pos (by rw [card_turn]; positivity) (γ.volume_pos S i)

variable {γ}

theorem tendsto_snd : Tendsto Prod.snd (γ.both S) γ.filter := Filter.tendsto_snd.mono_left curry_le_prod

theorem Lifts.tight (h : γ.Lifts W P) : γ.Tight W P := ⟨h.1, γ.cut W, γ.approx W, fun a ε p => by
  have sub : ∀ᶠ k in γ.both S, γ.cut W k ⊆ P k.2 :=
    eventually_both.2 (.of_forall fun t => ((eventually_all_finite (trunc_finite t W)).2 fun w m => h.mem w m.1).mono fun _ => Set.image_subset_iff.2)
  filter_upwards [sub, (((γ.approx W).tendsto (Problem.tame_size a)).sub ((h.tendsto a).comp tendsto_snd)).eventually_le_const
    ((sub_self (γ.dim W a)).trans_lt p)] with k s l
  exact ⟨s, by rw [excess_sol_eq_scaled_sub_mul_volume, Set.union_eq_right.2 s]; exact mul_le_mul_of_nonneg_right l (by simp)⟩⟩

namespace Tight

theorem copy : γ.Tight W P → ∀ e, γ.Tight (W.map (copyAlong e)) (P · |>.map (copyAlong e)) := fun ⟨f, _, a, h⟩ e => ⟨fun i => (f i).image _, _, a.copy e, fun b ε p =>
  (h b ε p).mono fun k ⟨s, l⟩ => ⟨Set.image_mono s, by
    rw [excess_of_ge₃ (Problem.sol_anti s), ← size_map (Omega.copy R e) (f _), ← size_map (Omega.copy R e) ((f _).subset s)] at l
    exact (excess_of_ge₃ (Problem.sol_anti (Set.image_mono s))).trans_le l⟩⟩

theorem union (m : κ → S.Mark) {x : ℕ → κ → α → R} {c : κ → α → F} (e : ∀ k a, γ.HasGerm (x · k a) (c k a)) :
    γ.Tight W P → γ.Tight (W ∪ .range fun k => (m k, c k)) fun i => P i ∪ .range fun k => (m k, x i k) := fun ⟨f, _, a, h⟩ =>
  ⟨fun i => (f i).union (Set.finite_range _), _, a.union (.range m e), fun b ε p => (h b ε p).mono fun k ⟨s, l⟩ => ⟨Set.union_subset_union_left _ s, by
    grw [Problem.sol_union, Problem.sol_union, excess_inf_le₃, excess_eq_zero_of_le₂ inf_le_right, excess_mono₄ inf_le_left le_rfl, l, add_zero]⟩⟩

theorem tendsto : γ.Tight W P → ∀ a, Tendsto (fun i => rdim R ((P i).sol (γ.un S i) (γ.round a i)) / S.volume (γ.n i)) γ.filter (𝓝 (γ.dim W a)) := by
  rintro ⟨-, Q, q, h⟩ a
  suffices t : Tendsto (fun k => rdim R ((P k.2).sol (γ.un S k.2) (γ.round a k.2)) / S.volume (γ.n k.2)) (γ.both S) (𝓝 (γ.dim W a)) from
    tendsto_iff_forall_eventually_mem.2 fun _ m => (eventually_both.1 (t.eventually_mem m)).exists.elim fun _ => id
  refine (q.dim a).congr_dist (Metric.tendsto_nhds.2 fun ε p => (h a _ (half_pos p)).mono fun k l => (half_lt_self p).trans_le' ?_)
  rw [dist_zero_right, dist_eq_norm, norm_norm, ← sub_div, ← excess_of_ge₃ (Problem.sol_anti l.1), Real.norm_of_nonneg (div_nonneg excess_nonneg₅ (by simp))]
  exact (div_le_iff₀ (γ.volume_pos S _)).2 l.2

set_option maxHeartbeats 800000 in
theorem isRational [DecidableEq ι] [Countable J] (h : γ.Tight W P) [γ.HasSections] {d : ℤ} (large : S.room ≤ d) {f : Matrix ι κ _} {e} (hf : (toric R S.width).Maps d e f)
    (x : ∀ i, Marked R R J _) [∀ i, FinDim R (x i).top] (act : ∀ i, (x i).act = (sheaf (γ.n i) (P i) d f).act) (top : ∀ i, (x i).top = (sheaf (γ.n i) (P i) d f).top)
    (mark : ∀ j, ∃ (m : S.Mark) (ν : Jets.Idx) (g : Matrix ι ν _) (e : _), (toric R S.width).Maps d e g ∧
      ∀ i r, r ∈ (x i).mark j ↔ ∀ a k, turned α _ (γ.n i) g r a k ∈ (S.marked R (γ.un S i)).mark m) : γ.IsRational (γ.scale S) x := by
  classical
  choose m ν g deg hg mark using mark
  obtain ⟨fin, Q, ⟨V, vf, rat, -, eq⟩, near⟩ := h
  refine isRational_of_near fun s ε pos => ?_
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt pos (card ι)
  obtain ⟨t, near⟩ := (eventually_both.1 (near (fun _ => d) η p)).exists
  have := (vf t).to_subtype
  let H := merge (merge od (ev.trans ev)) (od.trans ev) (forall_merge (p := fun s => ∀ t, s ≠ ev (od t)) (by simp) (by simp))
  have hH (c : R) : Heart.even (Omega.copy R (merge od (od.trans ev))) c = copyAlong H (evens c) := (merge_evens ..).trans (merge_evens ..).symm
  let M (j : Option (J ⊕ V t)) : Σ ν : Jets.Idx, Matrix ι ν (Toric R S.width) := j.elim ⟨.of κ, f⟩ (Sum.elim (⟨_, g ·⟩) fun _ => ⟨.of ι, 1⟩)
  let C := {x : ℕ → R // ∃ c, γ.emb c = UltraPower.mk _ x}
  let E (a b : α) : C := ⟨fun _ => (Pi.single a 1 : α → R) b, _, (HasGerm.one.single a b).symm⟩
  let K (j : Option J) : Conds (Option (J ⊕ V t)) C α := j.elim (.range (Sum.elim (fun a => (some none, E a))
    fun v : V t => (some (some (.inr v)), fun a => ⟨_, _, ((rat t v v.2).2 a).symm⟩))) fun j => .range fun a => (some (some (.inl j)), E a)
  have comm (a b : R) : Commute (copyAlong H (odds a)) (Heart.even (Omega.copy R (merge od (od.trans ev))) b) := by rw [hH]; exact (commute_halves ..).map _
  let T (i) := toricSpace (Omega.stage S R (γ.n i)) (γ.n i) ((copyAlong H).comp odds) comm d (·.elim .zero (·.elim m fun w : V t => w.1.1)) fun j => (M j).2
  have inst (i) : FinDim R (T i).top := finDim_toric ..
  have r : γ.IsRational (γ.scale S) T := isRational_toric γ _ H hH comm S.divides_room large _
    fun | none => ⟨_, hf⟩ | some (.inl j) => ⟨_, hg j⟩ | some (.inr _) => ⟨_, Jets.Scale.maps_one (a := 0)⟩
  refine ⟨_, _, _, fun i => (T i).derive K (·.1 i), inferInstance, r.derive (K := K) (by rintro (_ | _) <;> exact Set.finite_range _) Subtype.prop, near.mono fun i ⟨sub, l⟩ v => ?_⟩
  have : FinDim R ((T i).derive K (·.1 i)).top := inferInstance
  beta_reduce; generalize hy : (T i).derive K (·.1 i) = y at this
  have ya : y.act = (x i).act := by
    rw [act, ← hy]; exact RingHom.ext fun c => LinearMap.ext fun r => funext₂ fun a k => congrArg (r a k * · ⊗ₜ 1) ((copyAlong_merge_odds ..).trans (copyAlong_merge_odds ..))
  have key (r) : (r ∈ y.top ↔ r ∈ (sheaf (γ.n i) (Q (t, i)) d f).top) ∧ ∀ j, r ∈ y.top → (r ∈ y.mark j ↔ r ∈ (x i).mark j) := by
    have single {V J : Type} [AddCommGroup V] [Module R V] (x : Marked R R J V) (a r) : (x.form ((fun c : C => evens (c.1 i)) ∘ E a)) r = r a := by
      rw [form_apply, Finset.sum_eq_single a] <;> simp +contextual [E]
    have one (w : V t) (r) : r ∈ (T i).cond (some (some (.inr w))) ↔ ∀ k, r k ∈ (S.marked R (γ.un S i)).mark w.1.1 :=
      Set.mem_univ_pi.trans (forall_congr' fun k => iff_of_eq (congrArg (· ∈ (S.marked R (γ.un S i)).mark w.1.1)
        (congrFun (show pulled (Omega.stage S R (γ.n i)) (γ.n i) (1 : Matrix ι ι _) r = r by simp [Matrix.comp_one]) k)))
    subst hy
    simp only [Marked.derive, mem_sol, Conds.map, Set.forall_mem_image, K, Option.elim, Set.forall_mem_range, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.map, single, mark]
    refine ⟨.trans ?_ ((and_congr_left' mem_cross).trans and_assoc).symm, fun j h => (and_iff_right h.1).trans ⟨fun h a k => h a k trivial, fun h a k _ => h a k⟩⟩
    refine and_congr_right' (and_comm.trans (and_congr ?_ ?_))
    · simp only [mem_solutions, eq, Set.forall_mem_image]; rw [forall_comm, Subtype.forall]
      refine forall_congr' fun w => .trans (forall_congr' fun _ => ?_) (forall_comm (α := w ∈ V t))
      refine (one _ _).trans (forall_congr' fun k => iff_of_eq (congrArg _ ?_))
      rw [form_apply, Finset.sum_apply]; exact Finset.sum_congr rfl fun a _ => congrArg (r a k * · ⊗ₜ 1) ((copyAlong_merge_odds ..).trans (merge_evens ..))
    · refine .trans (forall_congr' fun a => ?_) funext_iff.symm
      show pulled _ _ f (r a) ∈ Submodule.pi .univ (fun _ => (S.marked R _).mark .zero) ↔ _
      rw [Blocks.mark_zero (γ.un_pos_blocks S i), Submodule.pi_univ_bot]; rfl
  have cut : (x i).solve s v = y.solve s v ⊓ Omega.cross ⊤ (solutions (γ.n i) spare (P i)) := Submodule.ext fun r => by
    rw [Submodule.mem_inf, mem_solve, mem_solve, and_right_comm, show r ∈ (x i).top ↔ r ∈ y.top ∧ r ∈ Omega.cross ⊤ (solutions (γ.n i) spare (P i)) from ?_]
    · exact and_congr_right fun m => forall₂_congr fun | none, _ => by rw [ya]; rfl | some j, _ => ya ▸ ((key _).2 j (y.act_top _ m.1)).symm
    rw [(key r).1, top]; simp only [sheaf, restrict, Submodule.mem_inf, mem_cross, mem_solutions, Submodule.mem_top]
    exact ⟨fun h => ⟨⟨⟨h.1.1, fun k w m => h.1.2 k w (sub m)⟩, h.2⟩, fun _ => trivial, h.1.2⟩, fun h => ⟨⟨h.1.1.1, h.2.2⟩, h.1.2⟩⟩
  rw [γ.round_int, ← excess_solutions_eq_excess_sol (Omega.copy R (ev.trans ev)) ((fin i).subset sub) (fin i)] at l
  rw [abs_sub_comm, ← sub_div, cut, ← exc, abs_of_nonneg (div_nonneg excess_nonneg₅ (γ.scale_pos S i).le), div_le_iff₀ (γ.scale_pos S i)]
  refine (excess_cross₂ (B := y.solve s v) fun r m => ((key r).1.1 m.1).1).trans ((mul_le_mul_of_nonneg_left l (by positivity)).trans ?_)
  grw [← lt.le]; simp; linarith

theorem isRational_sheaf [DecidableEq ι] (h : γ.Tight W P) [γ.HasSections] {d : ℤ} (large : S.room ≤ d) {f : Matrix ι κ _} {e} (hf : (toric R S.width).Maps d e f) :
    γ.IsRational (γ.scale S) fun i => sheaf (γ.n i) (P i) d f :=
  h.isRational large hf _ (fun _ => rfl) (fun _ => rfl) fun p => ⟨p.mark, .of ι, 1, d, Jets.Scale.maps_one, fun i r => sheaf_mark.trans (by simp [Matrix.comp_one])⟩

end Tight
end Germs
end GaussianVarieties
