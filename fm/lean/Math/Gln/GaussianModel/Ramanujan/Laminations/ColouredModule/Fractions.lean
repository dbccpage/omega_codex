import Gln.GaussianModel.Ramanujan.Laminations.Operators.Limit

noncomputable section

namespace RamanujanBound.Start

open CategoryTheory Filter TensorProduct Variety GrMod LeafTransversalData

variable {k : Type} [Field k] {X : Variety k} {U : Type} [AddCommGroup U] [Module k U] {δ l l' n : X.G} {p : ℕ} {D : ℕ → Type}
  [∀ e, SmallCategory (D e)] [∀ e, Abelian (D e)] [∀ e, SemiLength (D e)] (L : Levels (.id X) U δ p D) (R : ℕ → Type) [∀ e, Ring (R e)]
  [∀ e, Algebra k (R e)]

structure Coefficients where
  π (e : ℕ) : X.A ⊗[k] R e →+* Module.End (FreydMitchellRing (D e)) (L.level e).N
  op (e : ℕ) : U →ₗ[k] X.A ⊗[k] R e
  root_eq (e x) : (L.level e).root x = π e (algebraMap X.A _ x)
  op_eq (e u) : (L.level e).op u = π e (op e u)
  op_mem (e u) : op e u ∈ X.constDeg (R e) δ
  mem {e a l v} (g b w) : v ∈ X.constDeg (R e) (p ^ e • a + l) → ∃ w', (L.level e).incl (l + g) (a + b) w' = π e v ((L.level e).incl g b w)

variable (p) in
def powers : X.A →* ∀ e, X.A ⊗[k] R e := .pi fun e => (algebraMap X.A _).toMonoidHom.comp (powMonoidHom (p ^ e))

theorem powers_apply (x : X.A) (e) : powers p R x e = algebraMap X.A _ (x ^ p ^ e) := rfl

namespace Coefficients

variable {L R} (A : Coefficients L R) {t t' : X.Form} {v v' : ∀ e, X.A ⊗[k] R e} {u u' : Module.End X.A (L.sheaf 0).el}

structure Frac (l : X.G) (t : X.Form) (v : ∀ e, X.A ⊗[k] R e) (u : Module.End X.A (L.sheaf 0).el) : Prop where
  ne : t.val ∉ X.torsion X.A
  mem (e) : v e ∈ X.constDeg (R e) (p ^ e • l + t.deg)
  gives (b b') : l + b = b' → ∃ m : (L.sheaf 0).obj b ⟶ (L.sheaf 0).obj b',
    (∀ w, u ((L.sheaf 0).of _ b w) = (L.sheaf 0).of _ b' ((FreydMitchellEmbedding _).map m w)) ∧ L.Gives (fun e => A.π e (v e)) (m ≫ L.root t b')

theorem gives_mul (h : ∀ e, v e ∈ X.constDeg (R e) (p ^ e • l + t.deg)) {b b' b''} (e : l + b' = b'') {m' : (L.sheaf 0).obj b ⟶ _}
    {m : (L.sheaf 0).obj b' ⟶ _} (s : L.Gives (fun e => A.π e (v e)) (m ≫ L.root t b''))
    (s' : L.Gives (fun e => A.π e (v' e)) (m' ≫ L.root t' b')) {c : X.Form} (hc : t * t' = c) :
    L.Gives (fun e => A.π e (v e * v' e)) ((m' ≫ m) ≫ L.root c b'') := by
  subst e hc
  obtain ⟨n, hn⟩ := Levels.exists_gives (L := L) (g' := (t * t').deg) (T := fun e => A.π e (v e)) fun e w => A.mem t'.deg b' w (h e)
  obtain ⟨r, hr⟩ := Levels.exists_root (L := L) (g' := (t * t').deg) t'.mem (add_comm _ t.deg) (l + b')
  have := (s.comp hr).unique ((L.gives_root t' b').comp hn) fun e => by simp only [Pi.mul_apply, A.root_eq, ← map_mul, Algebra.commutes]
  rw [(L.gives_root (t * t') _).unique ((L.gives_root t _).comp hr) fun e => by simp [mul_comm t.val], Category.assoc, ← Category.assoc m, this,
    ← Category.assoc]
  simp only [map_mul]; exact s'.comp hn

theorem gives_act {b b' x} (h : x ∈ X.deg (b' - b)) : L.Gives (fun e => A.π e (powers p R x e)) ((L.sheaf 0).act b b' x ≫ L.root 1 b') := by
  convert (L.gives_act h).comp (L.gives_root 1 b') using 2 with e
  rw [powers_apply, ← A.root_eq, (L.level e).root_pow]; simp

theorem powers_mem {x : X.A} (h : x ∈ X.deg l) (e) : powers p R x e ∈ X.constDeg (R e) (p ^ e • l + (1 : X.Form).deg) :=
  tmul_mem_constDeg (by simpa using X.pow_mem h _) 1

theorem exists_frac (ht : t.val ∉ X.torsion X.A) (h : ∀ e, v e ∈ X.constDeg (R e) (p ^ e • l + t.deg)) : ∃ u, A.Frac l t v u := by
  have := L.isIso_root ht
  have ex (b : X.G) : ∃ m : (L.sheaf 0).obj b ⟶ _, L.Gives (fun e => A.π e (v e)) (m ≫ L.root t (l + b)) := by
    obtain ⟨n, hn⟩ := Levels.exists_gives (L := L) (g := 0) (g' := t.deg) (b := b) (b' := l + b) (T := fun e => A.π e (v e)) fun e w => by
      have := A.mem 0 b w (h e)
      rwa [add_zero] at this
    exact ⟨n ≫ inv (L.root t _), by rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  choose m s using ex
  refine ⟨(L.sheaf 0).descLin _ (fun b => ((L.sheaf 0).of _ (l + b)).comp ((FreydMitchellEmbedding _).map (m b)).hom.toAddMonoidHom) fun a b x hx w => ?_, ht, h, ?_⟩
  · have hx' : x ∈ X.deg (l + b - (l + a)) := by rwa [add_sub_add_left_eq_sub]
    have := (cancel_mono _).1 <| (A.gives_mul h rfl (s b) (A.gives_act hx) (mul_one t)).unique
      (A.gives_mul (powers_mem hx') (sub_add_cancel ..) (A.gives_act hx') (s a) (one_mul t)) fun e => by simp only [powers_apply, Algebra.commutes]
    refine .trans (congrArg ((L.sheaf 0).of _ _) ?_) ((L.sheaf 0).of_act _ hx' _)
    simpa only [Functor.map_comp, ModuleCat.comp_apply] using! congr((FreydMitchellEmbedding _).map $this w)
  · rintro b _ rfl; exact ⟨m b, fun w => descLin_of .., s b⟩

namespace Frac

variable {A}

theorem unique (h : A.Frac l t v u) (h' : A.Frac l t v' u') (e : ∀ᶠ e in atTop, v e = v' e) : u = u' := linear_ext fun b w => by
  obtain ⟨m, a, s⟩ := h.gives b _ rfl
  obtain ⟨m', a', s'⟩ := h'.gives b _ rfl
  have := L.isIso_root h.ne
  rw [a, a', (cancel_mono _).1 (s.eventually s' (e.mono fun _ => congrArg _))]

theorem mul [X.Integral] (h : A.Frac l t v u) (h' : A.Frac l' t' v' u') (e : l + l' = n) {c : X.Form} (hc : t * t' = c) :
    A.Frac n c (v * v') (u * u') where
  ne := hc ▸ mul_ne h.ne h'.ne
  mem i := by convert! SetLike.mul_mem_graded (h.mem i) (h'.mem i) using 2; rw [← e, ← hc, Form.deg_mul]; module
  gives b b' d := by
    have d : l + (l' + b) = b' := by rw [← add_assoc, e, d]
    obtain ⟨m, a, s⟩ := h.gives _ _ d
    obtain ⟨m', a', s'⟩ := h'.gives b _ rfl
    exact ⟨m' ≫ m, fun w => by rw [Module.End.mul_apply, a', a, Functor.map_comp]; rfl, A.gives_mul h.mem d s s' hc⟩

theorem add (h : A.Frac l t v u) (h' : A.Frac l t v' u') : A.Frac l t (v + v') (u + u') :=
  ⟨h.ne, fun e => add_mem (h.mem e) (h'.mem e), fun b b' e => by
    obtain ⟨m, a, s⟩ := h.gives b _ e
    obtain ⟨m', a', s'⟩ := h'.gives b _ e
    refine ⟨m + m', fun w => by rw [LinearMap.add_apply, a, a', Functor.map_add, ← map_add]; rfl, ?_⟩
    simp only [Pi.add_apply, map_add, Preadditive.add_comp]; exact s.add s'⟩

theorem zero (ht : t.val ∉ X.torsion X.A) : A.Frac l t 0 0 := by
  obtain ⟨u, h⟩ := A.exists_frac (l := l) (v := 0) ht fun _ => zero_mem _
  rwa [← add_eq_left.1 ((h.add h).unique h (by simp))]

theorem sum {ι : Type*} {v : ι → _} {u : ι → _} (ht : t.val ∉ X.torsion X.A) (s : Finset ι) (h : ∀ i, A.Frac l t (v i) (u i)) :
    A.Frac l t (∑ i ∈ s, v i) (∑ i ∈ s, u i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero ht
  | cons i s _ a => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i).add a

theorem self (ht : t.val ∉ X.torsion X.A) : A.Frac 0 t (algebraMap X.A _ t.val) 1 :=
  ⟨ht, fun _ => tmul_mem_constDeg (by simpa using t.mem) 1, fun b b' e => by
    obtain rfl := (zero_add b).symm.trans e
    exact ⟨𝟙 _, fun w => by rw [(FreydMitchellEmbedding _).map_id]; rfl, by simpa only [Category.id_comp, A.root_eq] using! L.gives_root t b⟩⟩

theorem smul [X.Integral] (h : A.Frac l t v u) (s : X.Form) (e : s.deg + l = n) : A.Frac n t (powers p R s.val * v) (s.val • u) :=
  mul (u := s.val • 1) ⟨one_ne, powers_mem s.mem, fun _ _ e => ⟨_, (L.sheaf 0).smul_of _ s.mem e, A.gives_act (eq_sub_of_add_eq e ▸ s.mem)⟩⟩ h e
    (one_mul t)

theorem mem_homDeg (h : A.Frac l t v u) : u ∈ (L.sheaf 0).el.homDeg (L.sheaf 0).el l := by
  intro b _ z
  obtain ⟨w, rfl⟩ := (GrMod.mem_deg ..).1 z
  obtain ⟨m, a, -⟩ := h.gives b _ (add_comm ..)
  rw [a]; exact of_mem ..

theorem commute_op (h : A.Frac l t v u) (r) : Commute u ((L.sheaf 0).op _ r).hom := linear_ext fun b w => by
  obtain ⟨m, a, -⟩ := h.gives b _ rfl
  rw [Module.End.mul_apply, Module.End.mul_apply, op_of, a, a, op_of, map_smul]

end Frac

theorem word_eq (e v) : (L.level e).word v = A.π e ((A.op e).liftBaseChange X.A v) := by
  induction v with
  | add _ _ a b => simp only [map_add, a, b]
  | tmul x u => rw [Level.word_tmul, A.root_eq, A.op_eq, ← map_mul, ← Algebra.smul_def]; rfl

theorem exists_poly (e) {n F} (h : F ∈ polyDeg U δ n l) :
    ∃ v ∈ X.constDeg (R e) l, v ∈ Algebra.adjoin X.A (.range (A.op e)) ∧ A.π e v = (L.level e).poly F := by
  refine polyDeg_induction h ?_ fun _ _ ⟨v, a, b, c⟩ ⟨w, a', b', c'⟩ => ⟨v + w, add_mem a a', add_mem b b', by rw [map_add, map_add, c, c']⟩
  rintro w - x hx
  clear h
  induction w using FreeMonoid.inductionOn' generalizing l with
  | one => exact ⟨algebraMap X.A _ x, tmul_mem_constDeg (by simpa using hx) 1, algebraMap_mem _ x, by rw [Level.poly_single_one, A.root_eq]⟩
  | of_mul i w h =>
    obtain ⟨v, a, b, c⟩ := h (l := l - δ) (by convert hx using 2; simp; module)
    exact ⟨_, by simpa using SetLike.mul_mem_graded (A.op_mem e (Module.Free.chooseBasis k U i)) a,
      Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨Module.Free.chooseBasis k U i, rfl⟩) b, by rw [map_mul, c, Level.poly_single_cons, A.op_eq]⟩

variable [X.Integral] [Fact p.Prime] [CharP k p] {x : (words U δ p).B}

theorem frac_action {F} (h : (words U δ p).IsFrac x l t F) (mem : ∀ e, v e ∈ X.constDeg (R e) (p ^ e • l + t.deg))
    (eq : ∀ e, A.π e (v e) = (L.level e).poly (F e)) : A.Frac l t v (L.action.ρ x) :=
  ⟨h.ne, mem, fun b b' e => ⟨_, fun w => (L.action.of_act h.mem e w).symm, by simp only [eq]; exact Levels.divides h e⟩⟩

theorem exists_frac_action (h : x ∈ (words U δ p).deg l) :
    ∃ t v, A.Frac l t v (L.action.ρ x) ∧ ∀ e, v e ∈ Algebra.adjoin X.A (.range (A.op e)) := by
  obtain ⟨t, F, h⟩ := Words.exists_isFrac h
  obtain ⟨n, b⟩ := h.bdd
  choose v a b c using fun e => A.exists_poly e (b e)
  exact ⟨t, v, A.frac_action h a c, b⟩

end Coefficients

end RamanujanBound.Start
