import Gln.GaussianModel.Varieties.Contraction.CurveKernel

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Module RamanujanBound Function Finset TensorProduct Local Local.Value

attribute [local irreducible] Value.eval Value.pure Value.map Mod.tensAct Value.sub Value.part Value.mark Layout.Kernel.value Layout.Kernel.part Layout.Kernel.δ

variable {A Λ α β ι κ ρ K : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} {v : Place A} [Ring Λ] [BigLength Λ] {S S' T : Blocks}
  [Fintype α] [Fintype β] [Fintype ι] [Fintype κ] [Fintype ρ]

namespace Layout
variable (L : Layout T G) (X : Variety A) [Embedded X T]

def solOn (Q : G.Value Λ) (x : S.Mark → Submodule Λ Q) (N : Submodule Λ Q) (W : Problem (S.prod T) G.Coef α) (c : ℚ) : Submodule Λ ((L.sec X Q).pi α) :=
  (L.sec X Q).sol (fun m => L.mark X Q (x (m <| .inl ·)) (m <| .inr ·)) W (L.top X Q N c)

theorem Kernel.conv_eq {Y : Variety A} [Embedded Y S] {L₀ : Layout S G} {tw c C} (K : L₀.Kernel Y tw c C) (W : Problem _ _ α) (M : G.Mod Λ _) (N a) :
    K.conv L X W M N a = L.solOn X (L₀.sec Y (K.value M)).toValue (L₀.mark Y _ ⊥) (L₀.top Y _ (K.part M (N (a + tw 1)) 1) (a + tw 1 : ℤ) ⊓ (K.δ M 0).ker) W :=
  funext (sol_inf_ker (K.linear_δ M 0).hom _ _ _)

variable {L X} in
theorem sheaf_solOn [Jets.Base X] {z : G.O} [Central z] {Q : G.Value Λ} {x : S.Mark → _} {N} (f : Q.Fine z N) (w : ∀ m, Q.Whole (x m)) {W : Problem (S.prod T) G.Coef α} {θ : G.Twist}
    (h : ∀ c ∈ W, ∀ a o, Commute (c.2 a).unop.1 (θ.map o)) (n : ℕ) : L.Sheaf X z (L.weak X ((L.sec X Q).pi α) θ) fun g => L.solOn X Q x N W (g + n) :=
  ((graded_sol f (fun _ => w _) _ W).twist n).sheaf θ fun _ o _ m => sol_map (Q := (L.sec X Q).toValue) (Q' := (L.sec X Q).toValue) ((L.sec X Q).op _)
    (fun c m a => op_comm (h c m a o).symm) (fun _ => whole_mark (w _) _ _) (fun a => whole_top f.whole _ _ _ ((mem_sol.1 m).1 a)) m

end Layout

variable (Z : Variety A) [e : Embedded Z T] [Jets.Base Z] {Q : v.Value Λ} {x : S.Mark → Submodule Λ Q} {N : Submodule Λ Q} (ψ : Problem (S.prod T) v.Coef α) (θ : v.Twist)

variable (Q x N) in
def Realises (M : v.Mod Λ ((Layout.fixed v.toLocal T).integral Z)) (N₁ N₀ : Submodule Λ M) (d : ℕ) : Prop :=
  ∃ (f : (α × Index Z 1 d → Q) →ₗ[Λ] M) (g : _) (ev : α → Dual A Z.A → M →ₗ[Λ] Q), (∀ o t, M.op o (f t) = f fun r => Q.op (θ.map o) (t r)) ∧
    M.toValue.Hom (Q.pi _) g ∧ LeftInverse g f ∧ (∀ s ∈ N₁, f (g s) = s) ∧ (∀ s ∈ N₀, (∀ a l, ev a l s = 0) → s = 0) ∧
    (∀ t, f t ∈ N₁ ↔ (∀ r, t r ∈ N) ∧ ∀ c ∈ ψ, ∀ k ∈ annihilatingForms₃ Z (c.1 <| .inr ·) d, ∑ p, Q.scalar (k p) (Q.form c.2 (t ⟨·, p⟩)) ∈ x (c.1 <| .inl ·)) ∧
    ∀ n : ℤ, ∀ y ∈ Z.deg (n • e.unit 1), ∀ a l t, ev a l (M.smul (fun _ => y) (f t)) = ∑ p, Q.scalar (algebraMap A _ (l (y * basis Z 1 d p))) (t (a, p))

theorem realises_solOn (h : Q.Whole N) (w : ∀ m, Q.Whole (x m)) (d : ℕ) (c) : letI L := Layout.fixed v.toLocal T
    Realises Z Q x N ψ θ (L.weak Z ((L.sec Z Q).pi α) θ) (L.solOn Z Q x N ψ d) (L.solOn Z Q x N ψ c) d := by
  let b := v.based Z d
  obtain ⟨f, hf⟩ : ∃ f : (α × Index Z 1 d → Q) →ₗ[Λ] α → _, ∀ t a, f t a = ∑ p, Q.pure (b.vec₁ p) (t (a, p)) :=
    ⟨.pi fun a => ∑ p, Q.pure (b.vec₁ p) ∘ₗ .proj (a, p), fun _ _ => LinearMap.sum_apply ..⟩
  have gf t a p : Q.eval ((v.based Z d).cov₁ p) (f t a) = t (a, p) := by simp only [hf, map_sum, b, Based.eval_vec]; simp
  have pt t a := hf t a ▸ sum_mem fun p (_ : p ∈ univ) => b.pure_mem p (t (a, p))
  refine ⟨f, .pi fun r => Q.eval (b.cov₁ r.2) ∘ₗ .proj r.1, fun a l => Q.eval (fun _ _ => l) ∘ₗ .proj a, fun o t => funext fun a => ?_,
    fun o s => funext fun r => (eval_op ..).trans (congrArg (Q.op · _) (θ.spare o)), fun t => funext fun _ => gf .., fun s m => funext fun a => (hf ..).trans (b.sum_pure (s := s a) ?_),
    fun s m z => funext fun a => Chain.eq_zero_of_const (m.1 a trivial) (z a), fun t => mem_sol.trans (and_congr ?_ (forall₂_congr fun c _ => ?_)), fun n y m a l t => ?_⟩
  · change Q.tensOp _ _ _ (θ.map o) (f t a) = f _ a
    simp only [hf, map_sum, op_pure]; rfl
  · exact ((Layout.top_nat ..).le (m.1 a trivial)).2
  · rw [Layout.top_nat, Prod.forall]
    exact forall_congr' fun a => (and_iff_left (pt t a)).trans ((b.mem_sub h.stable (pt t a)).trans (by simp only [b, gf]))
  · have : ((Layout.fixed v.toLocal T).sec Z Q).form c.2 (f t) = ∑ a, Q.tensOp _ _ _ (c.2 a).unop (f t a) := form_apply ..
    rw [this]
    refine (mem_mark_fixed Z (w _).stable _ (sum_mem fun a _ => whole_part _ _ (pt t a))).trans ?_
    simp only [map_sum, eval_op, gf, form_apply]; rfl
  · refine (Q.eval_smul (t := fun _ => y) ⟨_, (Layout.fixed v.toLocal T).adm_whole Z n, fun _ => m⟩ _ (f t a)).trans ?_
    rw [hf, map_sum]; exact sum_congr rfl fun p _ => eval_const _ (fun _ => rfl) _

theorem forall_family (σ : ι × κ ≃ ρ) {s : Set (κ → Qbar)} (z : 0 ∈ s) (t : ρ → Q) :
    (∀ k : ρ → Qbar, (∀ i, (fun p => k (σ (i, p))) ∈ s) → ∑ r, Q.scalar (k r) (t r) ∈ N) ↔ ∀ i, ∀ k ∈ s, ∑ p, Q.scalar (k p) (t (σ (i, p))) ∈ N := by
  classical
  simp only [← σ.sum_comp, Fintype.sum_prod_type]
  refine ⟨fun h i k m => ?_, fun h k m => sum_mem fun i _ => h i _ (m i)⟩
  simpa [apply_ite Q.scalar, DFunLike.ite_apply] using h (fun r => if (σ.symm r).1 = i then k (σ.symm r).2 else 0) fun j => by by_cases e : j = i <;> simp [e] <;> assumption

variable {Z ψ θ} {tw : ℕ → ℤ} {c d d' : ℕ} {a : ℤ} (B : Chain Z 1 tw c) {M : v.Mod Λ ((Layout.fixed v.toLocal T).integral Z)} {N' : ℤ → Submodule Λ M} {z : v.O}

variable (Q x N ψ θ d d') in
def Chain.Realised (P : v.Value Λ) (y : T.Mark → Submodule Λ P) (top : Submodule Λ P) : Prop :=
  ∃ (f : (α × B.Middle d d' → Q) →ₗ[Λ] P) (g : _), (∀ o t, P.op o (f t) = f fun r => Q.op (θ.map o) (t r)) ∧ P.Hom (Q.pi _) g ∧ LeftInverse g f ∧ (∀ s ∈ top, f (g s) = s) ∧
    (∀ t m, f t ∈ y m ↔ ∀ a (k : B.Middle d d' → _), (∀ u p, (k ⟨u, p, ·⟩) ∈ annihilatingForms₃ Z m d') → ∑ r, Q.scalar (k r) (t (a, r)) = 0) ∧
    ∀ t, f t ∈ top ↔ ((∀ r, t r ∈ N) ∧ ∀ c ∈ ψ, ∀ k : B.Middle d d' → _, (∀ u q, (k ⟨u, ·, q⟩) ∈ annihilatingForms₃ Z (c.1 <| .inr ·) d) →
      ∑ r, Q.scalar (k r) (Q.form c.2 (t ⟨·, r⟩)) ∈ x (c.1 <| .inl ·)) ∧ ∀ a, ∀ k ∈ B.equations d d', ∑ r, Q.scalar (k r) (t (a, r)) = 0

theorem Realises.exists_coords (r : Realises Z Q x N ψ θ M (N' (a + tw 1)) (N' (a + tw 0)) d) (h : (Layout.fixed v.toLocal T).Sheaf Z z M N') (eq : a + tw 1 = d') :
    letI L := Layout.fixed v.toLocal T; letI K := B.kernel v.toLocal
    B.Realised Q x N ψ θ d d' (L.sec Z (K.value M)).toValue (L.mark Z _ ⊥) (L.top Z (K.value M) (K.part M (N' (a + tw 1)) 1) (a + tw 1 : ℤ) ⊓ (K.δ M 0).ker) := by
  obtain ⟨f₀, g₀, ev, op₀, hg₀, gf₀, fg₀, ext, mem, sm⟩ := r
  obtain ⟨f, g, op, hg, gf, fg, H⟩ := B.exists_coords h eq
  have zero m d : 0 ∈ annihilatingForms₃ Z m d := ⟨0, by simp⟩
  let F : (α × B.Middle d d' → Q) →ₗ[Λ] B.V 1 × Index Z 1 d' → M := .pi fun r => f₀ ∘ₗ .funLeft Λ Q fun p => (p.1, r.1, p.2, r.2)
  have hF t r : F t r = f₀ fun p => t (p.1, r.1, p.2, r.2) := rfl
  let G : (B.V 1 × Index Z 1 d' → M) →ₗ[Λ] α × B.Middle d d' → Q := .pi fun r => .proj (r.1, r.2.2.1) ∘ₗ g₀ ∘ₗ .proj (r.2.1, r.2.2.2)
  refine ⟨f ∘ₗ F, G ∘ₗ g, fun o t => (op o _).symm.trans (congrArg f (funext fun _ => op₀ ..)),
    fun o s => funext fun r => (congrFun ((congrArg g₀ (congrFun (hg o s) _)).trans (hg₀ o _)) _), fun t => funext fun r => ?_, fun s m => ?_, fun t m => ((H _).2.1 m).trans ?_,
    fun t => (and_congr_right fun m => ((H _).2.2 m).1.trans ?_).trans (and_congr_left' ((H _).1.trans ?_))⟩
  · change g₀ (g (f (F t)) _) _ = _; rw [gf, hF, gf₀]
  · exact (congrArg f (funext fun r => fg₀ _ ((H (g s)).1.1 (by rw [fg s m.1]; exact m.1) r))).trans (fg s m.1)
  · have k (k : _ → Qbar) u : ∑ q, M.scalar (k q) (F t (u, q)) = f₀ fun p => ∑ q, Q.scalar (k q) (t (p.1, u, p.2, q)) := by
      simp only [scalar, RingHom.comp_apply, hF, op₀, AlgHom.commutes, ← map_sum]; exact congrArg f₀ (sum_fn ..)
    have l a := forall_family (N := ⊥) (.prodAssoc (B.V 1) (Index Z 1 d) _) (zero m d') (t ⟨a, ·⟩)
    simp only [Prod.forall, Submodule.mem_bot, Equiv.prodAssoc_apply] at l
    simp only [k, l, map_eq_zero_iff _ gf₀.injective, funext_iff, Prod.forall]
    exact ⟨fun h a u p k m => h k m u a p, fun h k m u a p => h a u p k m⟩
  · have k l w a l' : ev a l' (∑ r, M.smul (fun _ => coef l (basis Z 1 d' r.2).1 (B.d 0 r.1 w)) (F t r)) = ∑ r : B.Middle d d',
        Q.scalar (algebraMap A Qbar (dualDistrib A _ _ (l' ⊗ₜ l) (B.d 0 r.1 w * (basis Z 1 d r.2.1).1 ⊗ₜ (basis Z 1 d' r.2.2).1))) (t (a, r)) := by
      have (p q : Z.A) y : l' (coef l q y * p) = dualDistrib A _ _ (l' ⊗ₜ l) (y * p ⊗ₜ q) := by induction y <;> simp [add_mul, mul_comm (l _), *]
      simp only [map_sum, hF, fun u q => sm _ _ (coef_mem l q ((B.splits 0).right u w)), Fintype.sum_prod_type, this]
      exact sum_congr rfl fun _ _ => sum_comm
    exact ⟨fun z a _ ⟨l, e⟩ => e ▸ (k ..).symm.trans (by rw [z, map_zero]), fun z l w => ext _ (((H _).2.2 m).2 l w) fun a l' => (k ..).trans (z a _ ⟨(w, l', l), rfl⟩)⟩
  · have l (c : (S.prod T).Mark × _) := forall_family (N := x (c.1 <| .inl ·)) ((Equiv.prodAssoc (B.V 1) (Index Z 1 d') _).trans (.prodCongr 1 (.prodComm ..)))
      (zero (c.1 <| .inr ·) d) fun r => Q.form c.2 (t ⟨·, r⟩)
    simp only [hF, mem]
    exact ⟨fun h => ⟨fun r => (h (r.2.1, r.2.2.2)).1 (r.1, r.2.2.1), fun c m k n => (l c).2 (fun r => (h r).2 c m) k fun r => n r.1 r.2⟩,
      fun h r => ⟨fun _ => h.1 _, fun c m => (l c).1 (fun k n => h.2 c m k fun u q => n (u, q)) r⟩⟩

theorem Realises.exists_iso (r : Realises Z Q x N ψ θ M (N' (a + tw 1)) (N' (a + tw 0)) d) (h : (Layout.fixed v.toLocal T).Sheaf Z z M N') (eq : a + tw 1 = d')
    (wN : Q.Whole N) (w : ∀ m, Q.Whole (x m)) (x0 : x .zero = ⊥) (L : Layout S' v.toLocal) (X : Variety A) [Embedded X S'] (φ : Problem (T.prod S') K β) {j j' : K → v.Coef}
    (hj : ∀ k, θ.map (j k).unop = (j' k).unop) [Central z] : ∃ f, ((L.sec X Q).pi _).Hom ((B.kernel _).out β L X M) f ∧ Injective f ∧
      ∀ c, (L.solOn X Q x N (B.comp d d' ψ (φ.map j')) c).map f = (B.kernel _).conv L X (φ.map j) M N' a c := by
  classical
  rw [Layout.Kernel.conv_eq]
  have wt := (Layout.whole_top (L := .fixed v.toLocal T) (X := Z) ((B.kernel _).fine_part (h.fine (a + tw 1)) 1).whole (a + tw 1 : ℤ)).inf
    (N' := ((B.kernel _).δ M 0).ker) fun o q (m : _ = _) => ((B.kernel _).linear_δ M 0 o q).trans (by rw [m, map_zero])
  have := r.exists_coords B h eq
  suffices H : ∀ (P : v.Value Λ) (y : T.Mark → _) top, P.Whole top → B.Realised Q x N ψ θ d d' P y top → ∃ f, ((L.sec X Q).pi _).Hom ((L.sec X P).pi β) f ∧ Injective f ∧
    ∀ c, (L.solOn X Q x N (B.comp d d' ψ (φ.map j')) c).map f = L.solOn X P y top (φ.map j) c from H _ _ _ wt this
  clear wt this
  intro P y top wt this
  obtain ⟨f, g, op, hg, gf, fg, mk, mem⟩ := this
  let f' : ((α × β) × B.Middle d d' → Q) →ₗ[Λ] β → P := .pi fun b => f ∘ₗ .funLeft Λ Q fun r => ((r.1, b), r.2)
  have hf t b : f' t b = f fun r => t ((r.1, b), r.2) := rfl
  obtain ⟨F, hom, eF, cF, pF⟩ := L.exists_big X (f := f') fun o t => funext fun b => ((op ..).trans (by rw [θ.spare]; rfl)).symm
  obtain ⟨H, -, eH, -, pH⟩ := L.exists_big X (Q := P) (Q' := Q) (f := .pi fun r : (α × β) × B.Middle d d' => .proj (r.1.1, r.2) ∘ₗ g ∘ₗ .proj r.1.2)
    fun o t => funext fun r => congrFun (hg o _) _
  have inv : LeftInverse H F := fun s => funext fun r => Tens.ext fun l => by simp only [eH, eF]; exact congrFun (gf _) _
  have key c s : F s ∈ L.solOn X P y top (φ.map j) c ↔ s ∈ L.solOn X Q x N (B.comp d d' ψ (φ.map j')) c := by
    refine (L.mem_sol_iff X wt).trans (.trans (and_congr ⟨fun m => inv s ▸ pH _ _ m, pF _ s⟩ ?_) (L.mem_sol_iff X wN).symm)
    have fm (c : β → K) t : P.form (j ∘ c) (f' t) = f fun r => Q.form (j' ∘ c) fun b => t ((r.1, b), r.2) := by
      simp only [form_apply, hf, op, ← map_sum, comp_apply, hj]; exact congrArg f (sum_fn ..)
    have f₁ (c : α → v.Coef) (b : β) t : Q.form (fun p : α × β => if p.2 = b then c p.1 else 0) t = Q.form c (t ⟨·, b⟩) := by
      rw [form_apply, form_apply, Fintype.sum_prod_type_right, sum_eq_single b] <;> simp +contextual
    have f₂ (c : β → v.Coef) (a : α) t : Q.form (fun p : α × β => if p.1 = a then c p.2 else 0) t = Q.form c (t ⟨a, ·⟩) := by
      rw [form_apply, form_apply, Fintype.sum_prod_type, sum_eq_single a] <;> simp +contextual
    have f₃ (p : α × β) t : Q.form (Pi.single p 1) t = t p := by rw [form_apply, sum_eq_single p] <;> simp +contextual
    rw [Chain.comp, Q.holds_sliced fun m : (S.prod S').Mark => w (m <| .inl ·)]
    simp only [Holds, Problem.map, cF, Set.mem_union, or_imp, forall_and, Set.forall_mem_image, Set.forall_mem_image2, Set.forall_mem_range, Set.mem_univ, true_imp_iff,
      Prod.map_fst, Prod.map_snd, id, fm, hf, mk, mem, f₁, f₂, f₃, Blocks.Mark.inl, Blocks.Mark.inr, show x (fun i => Blocks.Mark.zero i) = ⊥ from x0, Submodule.mem_bot]
    have x0 q : q ∈ x (fun k => Blocks.Mark.zero (S := S.prod S') (.inl k)) ↔ q = 0 := SetLike.ext_iff.1 x0 q
    simp only [x0]
    have mk' c t m := (Iff.of_eq (congrArg (· ∈ y m) (fm c t))).trans (mk _ m)
    exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨fun u m r => a u m r.1.2 (r.1.1, r.2), ⟨fun w n β u m => b u m β w n, fun w n α u m => (mk' w.2 u _).1 (d n _ ((cF ..).ge ⟨u, m, rfl⟩)) α⟩,
      fun p u m => c u m p.2 p.1⟩, fun ⟨a, ⟨b, d⟩, c⟩ => ⟨⟨⟨fun u m _ _ => a u m _, fun u m β w n => b w n β u m⟩, fun u m β α => c (α, β) u m⟩,
        fun w n _ m => by obtain ⟨u, k, rfl⟩ := (cF ..).le m; exact (mk' ..).2 fun α => d n α u k⟩⟩
  refine ⟨F, hom, inv.injective, fun c => (Submodule.map_le_iff_le_comap.2 fun s => (key c s).2).antisymm fun s m => ?_⟩
  have : F (H s) = s := funext fun b => Tens.ext fun l => by simp only [eH, eF]; exact fg _ (mem_sub.1 (m.1 b trivial).1 l)
  exact ⟨_, (key ..).1 (by rwa [this]), this⟩

end GaussianVarieties.Contract
