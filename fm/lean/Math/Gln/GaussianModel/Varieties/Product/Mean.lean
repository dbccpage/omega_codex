import Gln.GaussianModel.Varieties.Product.FlatCycleProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound GaussianVarieties.Class Function Marked MulOpposite
open GaussianFoundations (Site)
open Angles.Exact (halves)

variable {F R α β ν : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype ν] {S T : Blocks} {γ : Germs F R} [IsHard (lin R)] [AlgClosed R] {B B' : Problem S F Unit}

theorem Flat.cl_union (h : Flat γ B) (k : Flat γ B') {A} (a : B.LiesOn A) (b : B'.LiesOn Aᶜ) (X) [Embedded X S] : γ.cl X (B ∪ B') = γ.cl X B * γ.cl X B' := by
  have := (k.choose_spec X h.regular.choose_spec a ((copy_refl B').symm ▸ b)).2
  rwa [copy_refl, mul_comm] at this

theorem Flat.union (h : Flat γ B) (k : Flat γ B') {A} (a : B.LiesOn A) (b : B'.LiesOn Aᶜ) : Flat γ (B ∪ B') := by
  have lies {W : Problem S F Unit} {A} (e : Site ↪ Site) (l : W.LiesOn A) : (W.map (copyAlong e)).LiesOn (e '' A) := Set.forall_mem_image.2 fun w m i => by
    obtain ⟨C, g, c, q⟩ := ClassSpace.exists_copyAlong e (w.2 i)
    exact (congrArg _ (copyAlong_eq c q)).mpr (((c.inter (l w m i)).image g).mono (by rintro _ ⟨s, m, rfl⟩; exact ⟨s, m.2, (q s m.1).symm⟩))
  refine ⟨h.choose + 1 + k.choose, fun X _ e n N C r x y => ?_⟩
  rw [h.cl_union k a b]
  rw [Problem.map, Set.image_union] at y ⊢
  obtain ⟨s, c⟩ := h.choose_spec X r x (y · <| .inl ·)
  obtain ⟨t, d⟩ := k.choose_spec X (e := e) (A := C ∪ e '' A) s (fun w m i => m.elim (x w · i |>.mono Set.subset_union_left) (lies e a w · i |>.mono Set.subset_union_right))
    fun w m i => ((y w (.inr m) i).inter (lies e b w m i)).mono (Set.compl_union .. ▸ Set.inter_subset_inter_right _ (Set.image_compl_subset e.injective))
  rw [← Set.union_assoc]
  exact ⟨t.mono (by omega), d.trans (by rw [c]; ring)⟩

theorem Flat.eventually_dim (X) [Embedded X S] (h : Flat γ B) (a₀ : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ (g : Sym) (N : Problem S F Unit) (A : Set Site), γ.RegularFrom a₀ N → N.LiesOn A →
    (B.map (g • ·)).LiesOn Aᶜ → γ.dim (N ∪ B.map (g • ·)) (fun _ => b) = Λ.dot (γ.cl X N) (Λ.line X γ (fun _ => b) * γ.cl X B) ∧ γ.defect (N ∪ B.map (g • ·)) (fun _ => b) = 0 := by
  obtain ⟨m, h⟩ := h
  filter_upwards [eventually_ge_atTop (a₀ + m + 1)] with b l g N A r x
  rw [← copy_smul]
  intro y
  obtain ⟨s, q⟩ := h X r x y
  exact ⟨by rw [dim_eq X (s.mono l), q, Λ.dot_def, ← mul_assoc, mul_comm, ray, Int.cast_natCast], (s.mono l).2 _ fun _ => le_rfl⟩

variable [IsHard (lin F)] [γ.HasSections]

theorem cl_mean [DecidableEq α] (X) [Embedded X S] {b} [NeZero b] {W V V' : Problem S F α} (c : W.Countable) (r : γ.RegularFrom b V) (r' : γ.RegularFrom b V') {φ : F →+* F}
    (comm : ∀ w ∈ V ∪ V', ∀ a c, Commute (φ c) (w.2 a)) {p : F} (i : p * p = p) (h : ∀ (y : Marked F F S.Mark F) v, v ∈ y.sol W.conds ↔
      y.act (op (φ p)) ∘ v ∈ y.sol V.conds ∧ y.act (op (φ (1 - p))) ∘ v ∈ y.sol V'.conds) : γ.RegularFrom b W ∧ γ.cl X W = ‖p‖ • γ.cl X V + (1 - ‖p‖) • γ.cl X V' := by
  choose μ t k using exists_test γ b X
  have mat (y : Marked F F S.Mark F) (c) (v : α → F) : y.mat (.diagonal fun _ => c) v = y.act (op c) ∘ v := by ext; simp [Matrix.diagonal_apply, apply_ite op, apply_ite y.act, DFunLike.ite_apply]
  have sub (y : Marked F F S.Mark F) (v : α → F) : y.act (op (φ (1 - p))) ∘ v = v - y.act (op (φ p)) ∘ v := by ext; simp
  have A (ℓ) := (t ℓ).multiple r (comm · <| .inl ·) (1 - p)
  have B (ℓ) := (t ℓ).multiple r' (comm · <| .inr ·) p
  obtain ⟨s, q⟩ := cl_iso X (W' := W ∪ .ker (.diagonal fun _ => φ p)) (.of_eq fun y z => by
    rw [sol_ker _ _ _ z, sol_ker _ _ _ z]
    exact Submodule.ext fun v => and_congr_left fun e => by simp [h, sub, (mat ..).symm.trans e, -map_sub]) (c.union (Set.countable_range _)) (B 0).1
  have gap (a : S.ι → ℝ) (l : ∀ k, b ≤ a k) : γ.gap W (.diagonal fun _ => φ p) (V ∪ .ker (.diagonal fun _ => φ (1 - p))) a = 0 := by
    obtain ⟨c, y, z, e⟩ := γ.exists_gap_model c (A 0).1.1 (Germs.pos_of_high l)
    rw [(e _).2, sol_ker _ _ _ z, excess_eq_zero_of_le₂, excess_eq_zero_of_le₂, add_zero, mul_zero]
    · intro v m
      have := (mat ..).symm.trans m.2
      have e := (sub_eq_zero.1 ((sub ..).symm.trans this)).symm
      exact ⟨v, (h y v).2 ⟨e.symm ▸ m.1, this ▸ zero_mem _⟩, (mat ..).trans e⟩
    rintro _ ⟨v, m, rfl⟩
    exact mat y _ v ▸ ⟨((h y v).1 m).1, (mat ..).trans (funext fun a => show (y.act _ * y.act _) (v a) = 0 by rw [← map_mul, ← op_mul, ← map_mul, mul_sub, mul_one, i]; simp)⟩
  have rW : γ.RegularFrom b W := ⟨c, fun a l => by
    simpa [s.2 a l, (A 0).1.2 a l, fun n : ℕ => gap _ fun k => le_add_of_le_of_nonneg (l k) n.cast_nonneg, -map_sub] using (γ.defect_three W (V ∪ .ker (.diagonal fun _ => φ (1 - p))) (.diagonal fun _ => φ p) a).1⟩
  refine ⟨rW, Module.eval_apply_injective ℝ (LinearMap.ext fun ℓ => show ℓ _ = ℓ _ from ?_)⟩
  rw [← k ℓ rW, ((t ℓ).add_of_gap rW (A 0).1.1 gap).2 (A 0).1, k ℓ s, q, ← k ℓ (B 0).1, (A ℓ).2, (B ℓ).2, k ℓ r, k ℓ r', rank_one_sub i]
  simp [add_comm]

def mean (p : F) (B B' : Problem S F Unit) : Problem S F Unit := B.map (odds · * evens p) ∪ B'.map (odds · * evens (1 - p))

theorem Projection.Multiplies.mean {q : Projection S T} {z z'} (h : q.Multiplies γ B z) (h' : q.Multiplies γ B' z') (c : B.Countable) (c' : B'.Countable) {p : F} (i : p * p = p) :
    q.Multiplies γ (mean p B B') (‖p‖ • z + (1 - ‖p‖) • z') := by
  classical
  obtain ⟨⟨m, h⟩, m', h'⟩ := And.intro h h'
  refine ⟨m + m' + 1, fun ε b N r => ?_⟩
  let e : Site ↪ Site := halves.symm.toEmbedding.trans ((Embedding.sumMap (.refl _) (.trans .inl halves.toEmbedding)).trans halves.toEmbedding)
  have copy {B n z} (h : γ.RegularFrom (b + n) (q.cross ε (Problem.map evens B) (N.map odds)) ∧ γ.cl (T.var Qbar) (q.cross ε (Problem.map evens B) (N.map odds)) = z) (l : n ≤ m + m') :
      letI V := q.cross ε ((Problem.map odds B).map evens) (N.map odds); γ.RegularFrom (b + (m + m' + 1)) V ∧ γ.cl _ V = z := by
    rw [show q.cross ε _ _ = (q.cross ε (Problem.map evens B) (N.map odds)).map (copyAlong e) by
      simp only [q.map_cross ε (map_zero _), map_map, evens, odds, ClassSpace.copyAlong_twice]; congr! 5 <;> exact Embedding.ext (by simp [e])]
    exact ⟨(regular_copy e h.1.1).2 (h.1.mono (by omega)), ((isCycle h.1).cl_copy _ e).2.trans h.2⟩
  obtain ⟨s, x⟩ := copy (h ε r) le_self_add
  obtain ⟨s', x'⟩ := copy (h' ε r) le_add_self
  have : NeZero (b + (m + m' + 1)) := ⟨by omega⟩
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, ← x, ← x']
  refine cl_mean _ (q.countable_cross ε (((c.image _).union (c'.image _)).image _) (r.1.image _)) s s' (φ := evens.comp evens) ?_ i fun y v => ?_
  · rintro w (m | m) a c <;> obtain ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, k, -, rfl⟩ | ⟨_, ⟨w, -, rfl⟩, k, -, rfl⟩ := m <;> dsimp only <;> split_ifs <;>
      first | exact .zero_right _ | exact (commute_halves ..).symm | exact (commute_halves ..).symm.map evens
  have top (x : F) : x ∈ y.top ↔ y.act (op (evens (evens p))) x ∈ y.top ∧ y.act (op (evens (evens (1 - p)))) x ∈ y.top :=
    ⟨fun h => ⟨y.act_top _ h, y.act_top _ h⟩, fun h => by simpa using add_mem h.1 h.2⟩
  have mark (j) (x : F) : x ∈ y.mark j ↔ y.act (op (evens (evens p))) x ∈ y.mark j ∧ y.act (op (evens (evens (1 - p)))) x ∈ y.mark j :=
    ⟨fun h => ⟨y.act_mark _ h, y.act_mark _ h⟩, fun h => by simpa using add_mem h.1 h.2⟩
  have mul (a b x) : y.act (op a) (y.act (op b) x) = y.act (op (b * a)) x := by simp
  have A (c f x) : y.act (op (evens (odds f))) (y.act (op (evens (evens c))) x) = y.act (op (evens (odds f * evens c))) x := by rw [mul, ← map_mul, commute_halves]
  have C (c f x) : y.act (op (odds f)) (y.act (op (evens c)) x) = y.act (op (evens c)) (y.act (op (odds f)) x) := by rw [mul, mul, commute_halves]
  simp only [mem_conds, Projection.cross, Product.mean, Problem.map, Set.mem_union, or_imp, forall_and, Set.forall_mem_image2, Set.forall_mem_image, Prod.map, form_apply, comp_apply, RingHom.comp_apply,
    apply_ite op, apply_ite y.act, DFunLike.ite_apply, op_zero, map_zero, LinearMap.zero_apply, A, C, ite_true, ← map_sum]
  exact ⟨fun ⟨t, ⟨a, b⟩, n⟩ => ⟨⟨(y.act_top _ <| t ·), a, (fun _ m k t => y.act_mark _ (n m k t))⟩, (y.act_top _ <| t ·), b, (fun _ m k t => y.act_mark _ (n m k t))⟩,
    fun ⟨⟨t, a, n⟩, t', b, n'⟩ => ⟨fun k => (top _).2 ⟨t k, t' k⟩, ⟨a, b⟩, fun w m k t => (mark ..).2 ⟨n m k t, n' m k t⟩⟩⟩

theorem SmoothOn.exists_add (h : SmoothOn T γ B) (h' : SmoothOn T γ B') (X) [Embedded X S] : ∃ C, SmoothOn T γ C ∧ γ.cl X C = (1 / 2 : ℝ) • (γ.cl X B + γ.cl X B') := by
  obtain ⟨p, (i : p * p = p), n⟩ := exists_idempotent F (r := 1 / 2) (by positivity) (by norm_num)
  have eq : (mean p B B').map γ.emb = mean (γ.emb p) (B.map γ.emb) (B'.map γ.emb) := by
    have this (e x) : γ.emb (copyAlong e x) = copyAlong e (γ.emb x) := Marked.map_copyAlong γ.emb.toOpHom e x
    exact (Set.image_union ..).trans (congrArg₂ _ ((map_map ..).trans (by simp [map_map, evens, odds, this])) ((map_map ..).trans (by simp [map_map, evens, odds, this])))
  have key {T} {q : Projection S T} : (∃ z, q.Multiplies γ.all (B.map γ.emb) z) → (∃ z, q.Multiplies γ.all (B'.map γ.emb) z) → ∃ z, q.Multiplies γ.all ((mean p B B').map γ.emb) z :=
    fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, eq ▸ a.mean b (h.countable.image _) (h'.countable.image _) (by rw [← map_mul, i])⟩
  have c : (mean p B B').Countable := (h.countable.image _).union (h'.countable.image _)
  refine ⟨_, ⟨c, by rintro _ (⟨w, m, rfl⟩ | ⟨w, m, rfl⟩); exacts [h.spots w m, h'.spots w m], key h.self h'.self, key h.fst h'.fst⟩, ?_⟩
  obtain ⟨⟨a, r⟩, b, r'⟩ := And.intro h.flat.regular h'.flat.regular
  refine (cl_mean X (b := a + b + 1) (V := B.map odds) (V' := B'.map odds) c ((regular_copy _ r.1).2 (r.mono (by omega))) ((regular_copy _ r'.1).2 (r'.mono (by omega))) (φ := evens)
    (by rintro _ (⟨w, -, rfl⟩ | ⟨w, -, rfl⟩) _ _ <;> exact (commute_halves ..).symm) i fun y v => ?_).2.trans ?_
  · have top : v () ∈ y.top ↔ y.act (op (evens p)) (v ()) ∈ y.top ∧ y.act (op (evens (1 - p))) (v ()) ∈ y.top := ⟨fun h => ⟨y.act_top _ h, y.act_top _ h⟩, fun h => by simpa using add_mem h.1 h.2⟩
    simp only [mem_conds, mean, Problem.map, Set.mem_union, or_imp, forall_and, Set.forall_mem_image, Prod.map, form_apply, comp_apply, (commute_halves ..).eq, op_mul, map_mul, Module.End.mul_apply]
    exact (and_congr_left' ((forall_congr' fun _ => top).trans forall_and)).trans and_and_and_comm
  erw [((isCycle r).cl_copy X _).2, ((isCycle r').cl_copy X _).2, n]; module

end GaussianVarieties.Product
