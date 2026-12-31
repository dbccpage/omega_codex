import Gln.GaussianModel.Varieties.Contraction.FixedCoordinates

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Module RamanujanBound Function Finset TensorProduct Local Local.Value

attribute [local irreducible] Value.eval Value.pure Value.map Mod.tensAct Value.sub Value.part Value.mark

variable {A Λ α β ι J : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} {v : Place A} [Ring Λ] [BigLength Λ] {S S' T : Blocks}
  [Fintype α] [Fintype β] [Fintype ι]

variable (G) in
structure Local.Twist where
  map : G.O →ₐ[Qbar] G.O
  spare (x) : map (G.spare x) = G.spare x
  shift : ∀ 𝔣 ∈ G.frames, ∀ x, map (𝔣.shift x) = 𝔣.shift (map x)

instance : One G.Twist := ⟨.id .., fun _ => rfl, fun _ _ _ => rfl⟩

namespace Local.Value
variable (Q : G.Value Λ)

def Holds (U : J → Set (α → Q)) (x : J → Submodule Λ Q) (W : Set (J × (α → G.Coef))) : Prop := ∀ w ∈ W, ∀ u ∈ U w.1, Q.form w.2 u ∈ x w.1

theorem holds_sliced {U} {x : J → Submodule Λ Q} (h : ∀ j, Q.Whole (x j)) (W : Set ((J × (α → G.Coef)) × Set (ι → Qbar))) :
    Q.Holds U x (sliced W) ↔ ∀ c ∈ W, ∀ u ∈ U c.1.1, ∀ k ∈ c.2, ∑ r, Q.scalar (k r) (Q.form c.1.2 (u ⟨·, r⟩)) ∈ x c.1.1 := by
  have eq (f : α → G.Coef) (k : ι → Qbar) u : Q.form (fun r : α × ι => k r.2 • f r.1) u = ∑ r, Q.scalar (k r) (Q.form f (u ⟨·, r⟩)) := by
    simp only [form_apply, Fintype.sum_prod_type_right, MulOpposite.unop_smul, Subalgebra.coe_smul]; simp [Algebra.smul_def, scalar]
  refine (Set.iUnion₂_subset_iff (t := {w : J × _ | ∀ u ∈ U w.1, Q.form w.2 u ∈ x w.1})).trans (forall₂_congr fun c _ => Set.forall_mem_image.trans ?_)
  simp only [Set.mem_ofPred_eq, eq]
  refine ⟨fun H u m k n => ?_, fun H k n u m => H u m k ((exists_gens c.2).choose_spec.1 n)⟩
  replace n := (exists_gens c.2).choose_spec.2.le (Submodule.subset_span n)
  induction n using Submodule.span_induction with
  | mem k n => exact H n u m
  | zero => simp
  | add _ _ _ _ a b => simpa [sum_add_distrib] using add_mem a b
  | smul r _ _ a => simpa [scalar] using h _ (algebraMap _ _ r) _ a

theorem scalar_op (c x q) : Q.scalar c (Q.op x q) = Q.op x (Q.scalar c q) := op_comm (Algebra.commute_algebraMap_left ..) q

theorem hom_single [DecidableEq α] (a : α) : Q.Hom (Q.pi α) (.single Λ (fun _ => Q) a) := fun x q =>
  funext fun b => (Pi.apply_single (fun _ => Q.op (G.spare x)) (fun _ => map_zero _) a q b).symm

end Local.Value

namespace Layout
variable (L : Layout S G) (X : Variety A) [e : Embedded X S] {Q Q' : G.Value Λ}

abbrev weak (M : G.Mod Λ (e.bounds L.u)) (θ : G.Twist) : G.Mod Λ (L.integral X) :=
  haveI k {H} (a : (L.integral X).Adm H) : (e.bounds L.u).Adm H := a.elim fun n => Bounds.mono _ (L.adm_whole X n)
  { carrier := M
    op := M.op.comp θ.map.toRingHom
    act := M.act
    act_add a := M.act_add (k a)
    act_mul a b := M.act_mul (k a) (k b)
    act_scalar m := (M.act_scalar m).trans (congrArg M.op (by rw [← G.spare_mat]; exact (θ.spare _).symm))
    act_shift a h x := by simpa [θ.shift _ Has.mem] using M.act_shift (k a) h (θ.map x) }

variable {L X} in
theorem Graded.sheaf {z : G.O} [Central z] {M : G.Mod Λ _} {N} (h : L.Graded X z M N) (θ : G.Twist) (k : ∀ c x, ∀ q ∈ N c, M.op (θ.map x) q ∈ N c) :
    L.Sheaf X z (L.weak X M θ) (N ·) :=
  ⟨fun _ => ⟨k _, fun q m => show M.op (θ.map z) q = 0 by rw [← Central.spare (z := z), θ.spare, Central.spare, h.kill _ q m], h.fin _⟩,
    fun a n => show M.Maps _ _ _ by simpa only [between_add, Int.cast_add] using h.maps a (a + n)⟩

def cuts (s : α → L.sec X Q) (m : S.Mark) : Set (α → Q) := {u | ∃ (n : ℕ) (ω : Fin n → Qbar) (l : Fin n → Cov (fun _ => X.A) L.frame),
  (∀ i u, ∀ x ∈ ((m.turn L.conj).ideal (L.u i)).map e.bar, ∑ k, ω k * (l k i u).baseChange Qbar x = 0) ∧ ∑ k, (Q.pi α).scalar (ω k) (fun a => Q.eval (l k) (s a)) = u}

theorem mem_sol_iff {x : J → Submodule Λ Q} {m : J → S.Mark} {W N c} {s : α → _} (w : Q.Whole N) : s ∈ (L.sec X Q).sol (fun j => L.mark X Q (x j) (m j)) W (L.top X Q N c) ↔
    (∀ a, s a ∈ Q.part _ _ fun i => X.deg (e.degree fun k => ⌈c * L.u i k⌉)) ∧ (∀ u ∈ L.cuts X s .zero, ∀ a, u a ∈ N) ∧ Q.Holds (L.cuts X s <| m ·) x W := by
  rw [mem_sol, ← and_assoc, top, ← mark_zero w]
  refine and_congr ⟨fun h => ⟨(h · |>.2), fun _ ⟨n, ω, l, z, q⟩ a => ?_⟩, fun h a => ⟨mem_mark.2 fun n ω l z => ?_, h.1 a⟩⟩ (forall₂_congr fun c _ => mem_mark.trans ?_)
  · rw [← q, Finset.sum_apply]; exact mem_mark.1 (h a).1 n ω l z
  · have := h.2 _ ⟨n, ω, l, z, rfl⟩ a; rwa [Finset.sum_apply] at this
  have {n} (ω : Fin n → Qbar) (l : Fin n → _) : ∑ k, Q.scalar (ω k) (Q.eval (l k) ((L.sec X Q).form c.2 s)) = Q.form c.2 (∑ k, (Q.pi α).scalar (ω k) fun a => Q.eval (l k) (s a)) := by
    rw [map_sum, form_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [map_sum, map_sum, form_apply]
    exact sum_congr rfl fun a _ => (congrArg _ (eval_op ..)).trans (by rw [coefs.shift, scalar_op]; rfl)
  simp only [this]
  exact ⟨fun h _ ⟨n, ω, l, z, q⟩ => q ▸ h n ω l z, fun h n ω l z => h _ ⟨n, ω, l, z, rfl⟩⟩

theorem exists_big {f} (h : (Q.pi α).Hom (Q'.pi β) f) : ∃ F, ((L.sec X Q).pi α).Hom ((L.sec X Q').pi β) F ∧
    (∀ l s b, Q'.eval l (F s b) = f (fun a => Q.eval l (s a)) b) ∧ (∀ s m, L.cuts X (F s) m = f '' L.cuts X s m) ∧
    ∀ E s, (∀ a, s a ∈ Q.part _ _ E) → ∀ b, F s b ∈ Q'.part _ _ E := by
  classical
  have k a b : Q.Hom Q' (.proj b ∘ₗ f ∘ₗ .single Λ (fun _ => Q) a) := fun x q => congrFun (h.comp (Q.hom_single a) x q) b
  obtain ⟨F, hom, ev⟩ : ∃ F, ((L.sec X Q).pi α).Hom ((L.sec X Q').pi β) F ∧ ∀ l s b, Q'.eval l (F s b) = f (fun a => Q.eval l (s a)) b := by
    choose F hom ev using fun a b => show ∃ F, (L.sec X Q).Hom (L.sec X Q') F ∧ ∀ l s, Q'.eval l (F s) = f (Pi.single a (Q.eval l s)) b from ⟨_, L.hom_map X (k a b), (k a b).eval⟩
    let P : (α → L.sec X Q) →ₗ[Λ] β → L.sec X Q' := .pi fun b => ∑ a, F a b ∘ₗ .proj a
    have p s b : P s b = ∑ a, F a b (s a) := LinearMap.sum_apply ..
    have c {u : End Λ _} {u' : End Λ _} (h : ∀ a b q, F a b (u q) = u' (F a b q)) s b : P (u ∘ s) b = u' (P s b) := by simp only [p, map_sum, ← h, comp_apply]
    exact ⟨P, ⟨fun x s => funext (c (fun a b => (hom a b).op x) s), fun m n s => funext (c (fun a b => (hom a b).act m n) s)⟩,
      fun l s b => by simp only [p, map_sum, ev]; rw [← Finset.sum_apply, ← map_sum, univ_sum_single]⟩
  have c {n} (ω : Fin n → Qbar) (l : Fin n → _) s : ∑ k, (Q'.pi β).scalar (ω k) (fun b => Q'.eval (l k) (F s b)) = f (∑ k, (Q.pi α).scalar (ω k) fun a => Q.eval (l k) (s a)) := by
    simp only [map_sum, h.scalar, ev]
  refine ⟨F, hom, ev, fun s m => Set.ext fun u => ?_, fun E s m b => mem_part.2 fun l z => by rw [ev, funext fun a => mem_part.1 (m a) l z]; exact congrFun f.map_zero b⟩
  simp only [cuts, c]
  exact ⟨fun ⟨n, ω, l, z, q⟩ => ⟨_, ⟨n, ω, l, z, rfl⟩, q⟩, fun ⟨_, ⟨n, ω, l, z, p⟩, q⟩ => ⟨n, ω, l, z, p ▸ q⟩⟩

end Layout

theorem eval_smul_pure {B T P : G.I → Type} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] [∀ i, Ring (T i)] [∀ i, Algebra A (T i)] [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]
    [∀ i, Module (T i) (P i)] [∀ i, IsScalarTower A (T i) (P i)] {𝓑 : Bounds A B} {𝒯 : Bounds A T} (M : G.Mod Λ 𝓑) {b} (h : (𝓑.tens 𝒯).Has b) (l : Cov P .one) (x : Vec P .one 𝒯) :
    (𝓑.Has fun i => coef (l i ()) (x.1 i ()) (b i)) ∧ ∀ q, M.eval l ((M.tens P .one 𝒯).smul b (M.pure x q)) = M.smul (fun i => coef (l i ()) (x.1 i ()) (b i)) q := by
  obtain ⟨_, a, m⟩ := h
  have ⟨H, _, c, _, le⟩ := a
  exact ⟨⟨H, c, fun i => coef_mem _ _ (le i (m i))⟩, fun q => (M.eval_act a (.diagonal m) ..).trans (by rw [M.smul_eq (.mul .one .one)]; rfl)⟩

namespace Chain
variable {Z : Variety A} [e : Embedded Z T] [Jets.Base Z] {tw : ℕ → ℤ} {c : ℕ} (B : Chain Z 1 tw c)

variable (G) in
abbrev kernel : (Layout.fixed G T).Kernel Z tw c (Fintype.card <| B.V ·) := { chain _ := B, frame := .one, pos _ := one_pos, card_le := by simp }

theorem eq_zero_of_const {Q : v.Value Λ} {N a s} (h : s ∈ (Layout.fixed v.toLocal T).top Z Q N a) (z : ∀ l, Q.eval (fun _ _ => l) s = 0) : s = 0 := by
  let b := (Layout.fixed v.toLocal T).based (X := Z) (g := fun _ => e.degree fun _ => ⌈a * (1 : ℕ)⌉) (β := fun _ => .of (Fin _))
    ⟨_, _, fun _ _ => Layout.ceil_le a 1, fun _ => le_rfl⟩ fun _ => finBasis ..
  rw [← b.sum_pure h.2]
  exact sum_eq_zero fun k _ => by rw [show Q.eval (b.cov₁ k) s = 0 from z (b.cov (Filter.nonempty_of_neBot v.filter.1).some k), map_zero]

theorem eval_δ (M : v.Mod Λ _) (l w d p u q) : M.eval (((B.kernel v.toLocal).based 0).cov₁ w) (((B.kernel _).value M).eval (fun _ _ => l) ((B.kernel _).δ M 0
    (((B.kernel _).value M).pure ((v.based Z d).vec₁ p) (M.pure (((B.kernel v.toLocal).based 1).vec₁ u) q)))) = M.smul (fun _ => coef l (basis Z 1 d p).1 (B.d 0 u w)) q := by
  have a := eval_smul_pure ((B.kernel _).half M) ((B.kernel _).has_diff 0) (fun _ _ => l) ((v.based Z d).vec₁ p)
  refine (congrArg _ (a.2 _)).trans (((eval_smul_pure M a.1 _ _).2 q).trans (congrArg (M.smul · q) (funext fun i => ?_)))
  have k (t : End A ((B.kernel v.toLocal).P i)) (y : Z.A) x : coef l y ((B.kernel _).mid t x) = coef l y x ⊗ₜ t := by induction x <;> simp [add_tmul, smul_tmul', *]
  simp [Layout.Kernel.diff, Layout.Kernel.elt, k, Layout.Kernel.unit, Based.cov₁, Based.vec₁, Based.dual, apply_ite (Based.cov _ _ _)]; rfl

set_option maxHeartbeats 400000 in
theorem exists_coords {z} {M : v.Mod Λ _} {N} (h : (Layout.fixed v.toLocal T).Sheaf Z z M N) {a : ℤ} {d : ℕ} (eq : a + tw 1 = d) :
    letI L := Layout.fixed v.toLocal T; letI K := B.kernel v.toLocal; letI top := L.top Z (K.value M) (K.part M (N (a + tw 1)) 1) (a + tw 1 : ℤ)
    ∃ f g, (M.toValue.pi (B.V 1 × Index Z 1 d)).Linear (L.sec Z (K.value M)).toValue f ∧ (L.sec Z (K.value M)).toValue.Hom (M.toValue.pi _) g ∧ LeftInverse g f ∧
      (∀ s ∈ top, f (g s) = s) ∧ ∀ t, (f t ∈ top ↔ ∀ r, t r ∈ N (a + tw 1)) ∧ (∀ m, f t ∈ L.mark Z _ ⊥ m ↔ ∀ k ∈ annihilatingForms₃ Z m d, ∀ u, ∑ p, M.scalar (k p) (t (u, p)) = 0) ∧
        (f t ∈ top → (K.δ M 0 (f t) = 0 ↔ ∀ l w, ∑ r, M.smul (fun _ => coef l (basis Z 1 d r.2).1 (B.d 0 r.1 w)) (t r) = 0) ∧
          ∀ l w, ∑ r, M.smul (fun _ => coef l (basis Z 1 d r.2).1 (B.d 0 r.1 w)) (t r) ∈ N (a + tw 0)) := by
  letI K := B.kernel v.toLocal
  let E n : Based .one K.bounds _ fun _ => B.V n := K.based n
  let b := v.based Z d
  let p u : M →ₗ[Λ] K.value M := M.pure ((E 1).vec₁ u)
  let q n u : K.value M →ₗ[Λ] M := M.eval ((E n).cov₁ u)
  have hp u : M.toValue.Linear _ (p u) := fun x m => (op_pure (Q := M.toValue) x _ m).symm
  have hq u : (K.value M).Hom M.toValue (q 1 u) := fun x m => eval_op (Q := M.toValue) (v.spare x) _ m
  have qp u w m : q 1 u (p w m) = if u = w then m else 0 := (E 1).eval_vec ..
  have pq s (m : s ∈ K.part M (N (a + tw 1)) 1) : ∑ u, p u (q 1 u s) = s := (E 1).sum_pure m.2
  have mp u s (m : s ∈ N (a + tw 1)) : p u s ∈ K.part M (N (a + tw 1)) 1 := pure_mem (h.fine _).whole.stable m fun i _ => Submodule.subset_span ((E 1).mem i u)
  have mq {n N} u s (m : s ∈ K.part M N n) : q n u s ∈ N := mem_sub.1 m.1 _
  have q0 {N} s (m : s ∈ K.part M N 0) (z : ∀ u, q 0 u s = 0) : s = 0 := ((E 0).sum_pure m.2).symm.trans (sum_eq_zero fun _ _ => (congrArg _ (z _)).trans (map_zero _))
  have st : (K.value M).Stable (K.part M (N (a + tw 1)) 1) := ((h.fine _).whole.sub.inf whole_part).stable
  have δ l w r u m : q 0 w ((K.value M).eval (fun _ _ => l) (K.δ M 0 ((K.value M).pure (b.vec₁ r) (p u m)))) = _ := B.eval_δ M l w d r u m
  clear_value p q
  obtain ⟨f, hf⟩ : ∃ f : (_ → M) →ₗ[Λ] _, ∀ t, f t = ∑ r : B.V 1 × Index Z 1 d, (K.value M).pure (b.vec₁ r.2) (p r.1 (t r)) :=
    ⟨∑ r : B.V 1 × Index Z 1 d, (K.value M).pure (b.vec₁ r.2) ∘ₗ p r.1 ∘ₗ .proj r, fun _ => LinearMap.sum_apply ..⟩
  have ef t r : (K.value M).eval (b.cov₁ r) (f t) = ∑ u, p u (t (u, r)) := by simp only [hf, map_sum, b.eval_vec, Fintype.sum_prod_type]; simp
  have gf t u r : q 1 u ((K.value M).eval (b.cov₁ r) (f t)) = t (u, r) := by simp [ef, qp]
  have δ t l w : q 0 w ((K.value M).eval (fun _ _ => l) (K.δ M 0 (f t))) = ∑ r, M.smul (fun _ => coef l (basis Z 1 d r.2).1 (B.d 0 r.1 w)) (t r) := by simp only [hf, map_sum, δ]
  refine ⟨f, .pi fun r => q 1 r.1 ∘ₗ (K.value M).eval (b.cov₁ r.2), fun x t => ?_, fun x s => funext fun r => (congrArg (q 1 r.1) (eval_op ..)).trans (hq ..),
    fun t => funext fun _ => gf .., fun s m => ?_, fun t => ⟨⟨fun m r => gf t r.1 r.2 ▸ mq _ _ (mem_sub.1 m.1 _),
      fun m => hf t ▸ sum_mem fun r _ => ?_⟩, fun m => ?_, fun m => ?_⟩⟩
  · rw [hf, hf, map_sum]; exact sum_congr rfl fun r _ => (congrArg _ (hp ..)).trans (op_pure ..).symm
  · rw [hf, Fintype.sum_prod_type_right]
    refine .trans (sum_congr rfl fun r _ => ?_) (b.sum_pure (s := s) ?_)
    · rw [← pq _ (mem_sub.1 m.1 (b.cov₁ r)), map_sum]; rfl
    rw [eq, Int.cast_natCast, Layout.top_nat] at m; exact m.2
  · rw [show ((a + tw 1 : ℤ) : ℚ) = d by rw [eq]; rfl, Layout.top_nat]; exact pure_mem st (mp _ _ (m r)) fun i _ => Submodule.subset_span (b.mem i _)
  · refine (mem_mark_fixed (Q := K.value M) Z whole_bot.stable m (hf t ▸ sum_mem fun _ _ => b.pure_mem ..)).trans ?_
    refine forall₂_congr fun k _ => ⟨fun (z : _ = _) u => ?_, fun z => ?_⟩
    · simpa only [map_sum, (hq u).scalar, show v.based Z d = b from rfl, gf, map_zero] using congrArg (q 1 u) z
    · simp only [show v.based Z d = b from rfl, ef, map_sum, ← (hp _).hom.scalar]; rw [sum_comm]; simp [← map_sum, z]
  · have k := K.δ_mem h (p := 0) m
    simp only [← δ]
    exact ⟨⟨fun z l w => by rw [z, map_zero, map_zero], fun z => eq_zero_of_const k fun l => q0 _ (mem_sub.1 k.1 _) (z l)⟩, fun l w => mq _ _ (mem_sub.1 k.1 _)⟩

end Chain
end GaussianVarieties.Contract
