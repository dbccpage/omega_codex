import Gln.GaussianModel.Varieties.MarkedSpace.Basic
import Gln.GaussianModel.Cohomology.Formula.ApproximateHomomorphisms
import Gln.GaussianModel.Cohomology.Field.Ultraproduct
import Gln.GaussianModel.Cohomology.Rank.Ultraproduct

noncomputable section
namespace GaussianVarieties.Marked
open GaussianCohomology MulOpposite Submodule Filter Topology GaussianFoundations.Laurent
open GaussianFoundations (Site)
open RamanujanBound (copyAlong lies_copyAlong)
variable {N C C' C'' J α I F F' : Type} [Ring N] [Ring C] [Fintype α] [OpField F] [OpField F'] {W : Conds J C α} {s t : Finset J} {S : Set Site} {δ ε : ℝ}

omit [Fintype α] in
theorem Conds.map_ofTuple (ρ : C →+* N) (w : Option J → C) (o : α → C) : (Conds.ofTuple s w o).map ρ = .ofTuple s (ρ <| w ·) (ρ <| o ·) := by
  simp [Conds.map, Conds.ofTuple, Set.image_image, Function.comp_def]

theorem map_copyAlong (φ : F →ₒ F') (e : Site ↪ Site) (a : F) : φ (copyAlong e a) = copyAlong e (φ a) := by
  obtain ⟨S, c, l⟩ := exists_lies a
  obtain ⟨g, h, k⟩ := FormsAsCovers.Hall.Angles.Values.exists_copy c l e
  rw [k, RamanujanBound.copyAlong_eq (φ.lies_iff.2 l) h, map_smul]

theorem mk_copyAlong (U : Ultrafilter ℕ) (e : Site ↪ Site) (a : ℕ → F) : UltraPower.mk U (copyAlong e <| a ·) = copyAlong e (UltraPower.mk U a) := by
  obtain ⟨S, c, l⟩ := exists_lies a
  have m := (isFieldProd_ultraPower (F := F) U).map_copy
  obtain ⟨g, h, k⟩ := FormsAsCovers.Hall.Angles.Values.exists_copy c ((isFieldProd_ultraPower U).lies l.apply) e
  simp only [k, RamanujanBound.copyAlong_eq (l.apply _) h, m]

theorem exists_pencil (h : W.Finite) : ∃ (κ : Type) (_ : Fintype κ) (A : α → κ → C) (m : κ → Option (Option J)),
    ∀ {N : Type} [Ring N] [Norm N] [Neumann N] (c : C →+* N) f k, (ofKernels c f k).dim W = Fintype.card α - mrank (.of fun a k => c (A a k) * (m k).elim 1 f) := by
  classical
  have := h.fintype
  refine ⟨α ⊕ W, inferInstance, fun a => Sum.elim (if a = · then 1 else 0) (·.1.2 a), Sum.elim (fun _ => some none) (·.1.1.map some), fun {N} _ _ _ c f k => ?_⟩
  rw [eq_sub_iff_add_eq, ← show rdim N (α → N) = Fintype.card α by simp]
  refine .trans (congrArg (fun A : Submodule N _ => rdim N A + _) (Submodule.ext fun r => ?_)) (realDim_ker_add_lrank _)
  simp only [mem_sol, LinearMap.mem_ker, funext_iff, Sum.forall, Subtype.forall]
  refine and_congr (by simp [Matrix.vecMul, dotProduct]) (forall₂_congr ?_)
  rintro ⟨_ | j, o⟩ _ <;> simp [Matrix.vecMul, dotProduct, Finset.sum_mul, mul_assoc]

theorem mrank_apart {κ : Type} [Fintype κ] {A : α → κ → F} {b : κ → F} (l : ∀ a k, Lies Sᶜ (A a k)) (o : ∀ k, Lies S (b k)) :
    mrank (.of fun a k => odds (A a k) * evens (b k)) = mrank (.of fun a k => A a k * b k) := by
  classical
  simpa [Angles.Exact.pencilRank, Angles.Exact.dot, apply_ite] using Angles.Exact.pencilRank_apart (A := fun a k i => if k = i then A a k else 0)
    (fun a k i => by split_ifs; exacts [l .., (lying F _).zero_mem]) o

theorem dim_apart (h : W.Finite) {c : C →+* F} {f : Option J → F} (l : ∀ a, Lies Sᶜ (c a)) (o : ∀ j, Lies S (f j)) (k) :
    (ofKernels c f k).dim W = (ofTuple f).dim (W.map c) := by
  obtain ⟨κ, _, A, m, e⟩ := exists_pencil h
  rw [e, dim, ← sol_along, ← mrank_apart (fun _ _ => l _) fun k => by cases m k; exacts [(lying F _).one_mem, o _]]
  refine .symm ((e (odds.comp c) (evens <| f ·) fun _ _ => commute_halves ..).trans ?_)
  congr! with a k; cases m k <;> simp

theorem dim_copy {W : Conds J F α} (h : W.Finite) (e e' : Site ↪ Site) (f : Option J → F) :
    (ofTuple (copyAlong e' <| f ·)).dim (W.map (copyAlong e)) = (ofTuple f).dim W := by
  classical
  obtain ⟨κ, _, A, m, k⟩ := exists_pencil h
  rw [k, dim, ← sol_along]
  refine (k (odds.comp (copyAlong e)) (evens <| copyAlong e' <| f ·) fun _ _ => commute_halves ..).trans (congrArg _ ?_)
  have := Angles.Exact.pencilRank_copy (fun a k i => if k = i then A a k else 0) (fun k => (m k).elim 1 f) e e'
  simp only [Angles.Exact.pencilRank, Angles.Exact.dot] at this
  convert this using 2 <;> ext a k <;> cases e : m k <;> simp [apply_ite, e]

theorem tendsto_dim_kernels [Norm N] [Neumann N] (h : W.Finite) {U : Ultrafilter I} (π : (I → F) →+* N) (lim : ∀ x, Tendsto (‖x ·‖) U (𝓝 ‖π x‖))
    (c : I → C →+* F) (f : I → Option J → F) (k) {c' : C →+* N} {f' : Option J → N} (ec : ∀ a, π (c · a) = c' a) (ef : ∀ j, π (f · j) = f' j) (k') :
    Tendsto (fun i => (ofKernels (c i) (f i) ((k : ∀ i a j, Commute (c i a) (f i j)) i)).dim W) U (𝓝 ((ofKernels c' f' k').dim W)) := by
  obtain ⟨κ, _, A, m, e⟩ := exists_pencil h
  simp only [e]
  refine .const_sub _ ?_
  convert tendsto_mrank U (R := fun _ => F) π lim (fun i => .of fun a k => c i (A a k) * (m k).elim 1 (f i)) using 3
  ext a k
  cases e : m k <;> simp only [e, Matrix.of_apply, Option.elim, mul_one, ← ec, ← ef, ← map_mul, Pi.mul_def]

theorem tendsto_dim (U : Ultrafilter ℕ) {W : Conds J (ℕ → F) α} (h : W.Finite) (f : ℕ → Option J → F) :
    Tendsto (fun i => (ofTuple (f i)).dim (W.map (· i))) U (𝓝 ((ofTuple fun j => UltraPower.mk U (f · j)).dim (W.map (UltraPower.mk U)))) := by
  rw [dim, ← sol_along]
  refine (tendsto_dim_kernels h _ (isFieldProd_ultraPower U).tendsto (fun i => odds.comp (Pi.evalRingHom _ i)) (evens <| f · ·) (fun _ _ _ => commute_halves ..)
    (c' := odds.comp (UltraPower.mk U)) (mk_copyAlong U _) (fun j => mk_copyAlong U _ (f · j)) fun _ _ => commute_halves ..).congr fun i => ?_
  exact congrArg (fun A : Submodule F _ => rdim F A) ((ofTuple (f i)).sol_along (Pi.evalRingHom (fun _ => F) i) W)

theorem dim_emb (φ : F →ₒ F') {W : Conds J F α} (h : W.Finite) (f : Option J → F) : (ofTuple (φ <| f ·)).dim (W.map φ) = (ofTuple f).dim W := by
  obtain ⟨κ, _, A, m, e⟩ := exists_pencil h
  rw [e, ← mrank_map _ φ, dim, ← φ.coe_toRingHom, ← sol_along]
  refine (e (odds.comp φ.toRingHom) (evens <| φ <| f ·) fun _ _ => commute_halves ..).trans ?_
  congr 2; ext a k; cases e : m k <;> simp [e, odds, evens, map_copyAlong]

def pair (s : Finset J) (w f : Option J → F) : ℝ := rdim F ((ofTuple f).solve s w)

variable {w f g : Option J → F} {ψ : F}

theorem solve_apart {c : C →+* F} (l : ∀ a, Lies Sᶜ (c a)) (o : ∀ j, Lies S (f j)) (k) (w) : rdim F ((ofKernels c f k).solve s w) = pair s (c <| w ·) f := by
  simp only [pair, rdim_solve_eq_dim, dim_apart (Conds.uses_ofTuple ..).1 l o, Conds.map_ofTuple, map_one]

theorem pair_copy (e e' : Site ↪ Site) : pair s (copyAlong e <| w ·) (copyAlong e' <| f ·) = pair s w f := by
  simpa only [pair, rdim_solve_eq_dim, Conds.map_ofTuple, map_one] using dim_copy (Conds.uses_ofTuple (s := s) w fun _ : Unit => 1).1 e e' f

theorem pair_emb (φ : F →ₒ F') : pair s (φ <| w ·) (φ <| f ·) = pair s w f := by
  simpa only [pair, rdim_solve_eq_dim, ← φ.coe_toRingHom, Conds.map_ofTuple, map_one] using dim_emb φ (Conds.uses_ofTuple (s := s) w fun _ : Unit => 1).1 f

theorem tendsto_pair (U : Ultrafilter ℕ) (s : Finset J) (w f : ℕ → Option J → F) :
    Tendsto (fun i => pair s (w i) (f i)) U (𝓝 (pair s (fun j => UltraPower.mk U (w · j)) fun j => UltraPower.mk U (f · j))) := by
  have := tendsto_dim U (Conds.uses_ofTuple (s := s) (fun j i => w i j) fun _ : Unit => 1).1 f
  have e (i) : (Conds.ofTuple s (fun j i => w i j) fun _ : Unit => 1).map (· i) = .ofTuple s (w i) fun _ => 1 := Conds.map_ofTuple (Pi.evalRingHom (fun _ => F) i) ..
  simpa only [pair, rdim_solve_eq_dim, e, Conds.map_ofTuple, map_one] using this

theorem mem_solve_kernels {c : C →+* N} {f : Option J → N} {k w v} :
    v ∈ (ofKernels c f k).solve s w ↔ v * f none = 0 ∧ v * c (w none) = 0 ∧ ∀ j ∈ s, v * c (w j) * f j = 0 := by
  simp [mem_solve, Option.forall]

theorem lies_oddPart (a : F) : Lies (Set.range (Function.Embedding.trans .inr Angles.Exact.halves.toEmbedding))ᶜ (odds a) :=
  (lies_copyAlong _ a).mono (Set.range_subset_iff.2 (by simp))

theorem pair_comm : pair s w f = pair s f w := by
  refine .trans ?_ ((solve_apart (c := evens) (fun a => (compl_compl (α := Set Site) _).symm ▸ lies_copyAlong _ a) (lies_oddPart <| w ·)
    (fun _ _ => (commute_halves ..).symm) f).trans (pair_copy ..))
  exact congrArg (fun A : Submodule F F => rdim F A) (Submodule.ext fun v => by simp only [mem_solve_kernels, (commute_halves (F := F) ..).right_comm]; tauto)

theorem pair_nonneg : 0 ≤ pair s w f := realModuleDim_nonneg
theorem rdim_leftIdeal_le_one (A : Submodule F F) : rdim F A ≤ 1 := (realModuleDim_mono le_top).trans (by simp)
theorem pair_le_one : pair s w f ≤ 1 := rdim_leftIdeal_le_one _

theorem exists_proj (a b : F) : ∃ p : F, p * a = 0 ∧ p * b = 0 ∧ ∃ c d, p = 1 - a * c - b * d := by
  obtain ⟨c, h⟩ := OpField.regular a
  obtain ⟨d, k⟩ := OpField.regular ((1 - a * c) * b)
  refine ⟨(1 - (1 - a * c) * b * d) * (1 - a * c), ?_, ?_, c - c * b * d * (1 - a * c), d * (1 - a * c), by noncomm_ring⟩
  · rw [mul_assoc, one_sub_mul _ a, h, sub_self, mul_zero]
  · rw [mul_assoc, one_sub_mul (_ * d), k, sub_self]

def proj (a b : F) : F := (exists_proj a b).choose

variable {a b h : F}

@[simp] theorem proj_left : proj a b * a = 0 := (exists_proj a b).choose_spec.1
@[simp] theorem proj_right : proj a b * b = 0 := (exists_proj a b).choose_spec.2.1
theorem proj_eq (a b : F) : ∃ c d, proj a b = 1 - a * c - b * d := (exists_proj a b).choose_spec.2.2

theorem act_proj {Λ V : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] (ρ : Fᵐᵒᵖ →+* Module.End Λ V) {v} :
    ρ (op (proj a b)) v = v ↔ ρ (op a) v = 0 ∧ ρ (op b) v = 0 :=
  ⟨fun e => by rw [← e]; simp only [← Module.End.mul_apply, ← map_mul, ← op_mul, proj_left, proj_right]; simp, fun e => by obtain ⟨c, d, k⟩ := proj_eq a b; simp [k, e]⟩

theorem mul_proj (ρ : F →+* N) {v : N} : v * ρ (proj a b) = v ↔ v * ρ a = 0 ∧ v * ρ b = 0 := act_proj ((Module.toModuleEnd N N).comp ρ.op)
@[simp] theorem proj_idem : proj a b * proj a b = proj a b := (mul_proj (.id F)).2 (by simp)

def Carries (s : Finset J) (δ : ℝ) (f g : Option J → F) (ψ : F) : Prop := ∀ j ∈ s.insertNone, ∃ c d, ‖ψ * g j - f none * c - f j * d‖ ≤ δ

theorem norm_proj_le : ‖proj a b * h‖ ≤ δ ↔ ∃ c d, ‖h - a * c - b * d‖ ≤ δ :=
  ⟨fun l => let ⟨c, d, k⟩ := proj_eq a b; ⟨c * h, d * h, by simpa [k, sub_mul, mul_assoc] using l⟩,
    fun ⟨c, d, l⟩ => by simpa [mul_sub, ← mul_assoc] using (rank_mul_le_right (proj a b) _).trans l⟩

theorem Carries.mono (h : Carries t δ f g ψ) (l : s ⊆ t) (k : δ ≤ ε) : Carries s ε f g ψ := fun j m =>
  norm_proj_le.1 ((norm_proj_le.2 (h j (Finset.insertNone.monotone l m))).trans k)

theorem Carries.map (h : Carries s δ f g ψ) (ρ : F →+* F') : Carries s δ (ρ <| f ·) (ρ <| g ·) (ρ ψ) := fun j m =>
  let ⟨c, d, l⟩ := h j m; ⟨ρ c, ρ d, by simpa only [← map_mul, ← map_sub, Neumann.norm_map]⟩

theorem Carries.loss_le [Norm N] [Neumann N] (h : Carries s δ f g ψ) (ρ : F →+* N) (c : C →+* N) (k k') :
    (ofKernels c (ρ <| f ·) k).loss (ofKernels c (ρ <| g ·) k') s (.mulRight N (ρ ψ)) ≤ (s.card + 1) * (2 * δ) := by
  have key (j) (m : j ∈ s.insertNone) : exc (((ofKernels c (ρ <| f ·) k).part j).map (.mulRight N (ρ ψ))) (LinearMap.mulRight N (ρ (g j))).ker ≤ δ := by
    grw [exc_ker_eq_rdim_map, ← norm_proj_le.2 (h j m), ← Neumann.norm_map ρ, ← realDim_span_singleton]
    refine realModuleDim_mono ?_
    rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
    exact mem_span_singleton.2 ⟨v, by simp [← mul_assoc, (mul_proj (a := f none) (b := f j) ρ (v := v)).2 (by cases j; exacts [⟨m, m⟩, m])]⟩
  refine (Finset.sum_le_card_nsmul _ _ (2 * δ) fun j m => ?_).trans (by simp)
  rw [show (ofKernels c (ρ <| g ·) k').part j = (LinearMap.mulRight N (ρ (g none))).ker ⊓ (LinearMap.mulRight N (ρ (g j))).ker by cases j; exacts [(inf_idem _).symm, rfl], two_mul]
  exact excess_inf_le₃.trans (add_le_add ((excess_mono₄ (map_mono (part_le _ j)) le_rfl).trans (key none (by simp))) (key j m))

theorem eventually_kills (U : Ultrafilter ℕ) {a b h : ℕ → F} (k : ∃ c d, ‖UltraPower.mk U h - UltraPower.mk U a * c - UltraPower.mk U b * d‖ ≤ δ) (l : δ < ε) :
    ∀ᶠ i in U, ∃ c d, ‖h i - a i * c - b i * d‖ ≤ ε := by
  have p := isFieldProd_ultraPower (F := F) U
  simp only [p.surjective.exists, ← map_mul, ← map_sub] at k
  obtain ⟨c, d, k⟩ := k
  exact ((p.tendsto _).eventually_le_const (k.trans_lt l)).mono fun i h => ⟨_, _, h⟩

theorem Carries.eventually (U : Ultrafilter ℕ) {f g : ℕ → Option J → F} {ψ : ℕ → F}
    (h : Carries s δ (fun j => UltraPower.mk U (f · j)) (fun j => UltraPower.mk U (g · j)) (UltraPower.mk U ψ)) (l : δ < ε) : ∀ᶠ i in U, Carries s ε (f i) (g i) (ψ i) :=
  (eventually_all_finset _).2 fun j m => eventually_kills U (h := fun i => ψ i * g i j) (by simpa only [← map_mul, Pi.mul_def] using h j m) l

def kernel (f : Option J → F) (ψ : F) (j : Option J) : F := j.elim (1 - proj (f none) ψ) (f ·)

theorem solve_kernel (ρ : F →+* N) (c : C →+* N) (k k' w) :
    (ofKernels c (ρ <| kernel f ψ ·) k').solve s w = (ofKernels c (ρ <| f ·) k).solve s w ⊓ (LinearMap.mulRight N (ρ ψ)).ker := by
  ext v
  simp only [mem_inf, mem_solve_kernels, kernel, Option.elim, map_sub, map_one, mul_one_sub, sub_eq_zero, eq_comm (a := v), mul_proj, LinearMap.mem_ker, LinearMap.mulRight_apply]
  tauto

theorem pair_kernel : pair s w (kernel f ψ) = rdim F ↥((ofTuple f).solve s w ⊓ (LinearMap.mulRight F (evens ψ)).ker) := by rw [pair, solve_kernel]

end GaussianVarieties.Marked
