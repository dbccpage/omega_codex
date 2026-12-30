import Gln.GaussianModel.Ramanujan.Laminations.Operators.FreeAlgebraUltraproduct
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Levels
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Action

noncomputable section

namespace RamanujanBound.LeafTransversalData

open CategoryTheory Filter Variety GrMod TensorProduct

variable {k : Type} [Field k] {X Y : Variety k} {f : Variety.Map Y X} {U : Type} [AddCommGroup U] [Module k U] {δ a g g' l : X.G} {b b' : Y.G}

theorem exists_action {D : Type} [SmallCategory D] [Abelian D] (𝒜 : X.Alg) (M : Y.Sheaf D) (act : X.G → 𝒜.B → ∀ b b', M.obj b ⟶ M.obj b')
    (add : ∀ a b, ∀ x ∈ 𝒜.deg a, ∀ y ∈ 𝒜.deg a, act a (x + y) b (f.deg a + b) = act a x _ _ + act a y _ _)
    (mul : ∀ a a' b, ∀ x ∈ 𝒜.deg a, ∀ y ∈ 𝒜.deg a', act (a + a') (x * y) b (f.deg a + (f.deg a' + b)) = act a' y b (f.deg a' + b) ≫ act a x _ _)
    (alg : ∀ a b, ∀ s ∈ X.deg a, act a (algebraMap X.A _ s) b (f.deg a + b) = M.act _ _ (f.ring s))
    (comm : ∀ a b c, ∀ x ∈ 𝒜.deg a, ∀ y ∈ Y.deg (c - b), M.act b c y ≫ act a x c (f.deg a + c) = act a x b (f.deg a + b) ≫ M.act _ _ y) :
    ∃ α : 𝒜.Action f M, ∀ a b, ∀ x ∈ 𝒜.deg a, α.act b (f.deg a + b) x = act a x _ _ := by
  obtain ⟨ρ, h⟩ : ∃ ρ : 𝒜.B →+ Module.End Y.A M.el, ∀ {a b b' x}, x ∈ 𝒜.deg a → f.deg a + b = b' →
      ∀ m, ρ x (M.of (FreydMitchellEmbedding D) b m) = M.of (FreydMitchellEmbedding D) b' ((FreydMitchellEmbedding D).map (act a x b b') m) := by
    refine ⟨𝒜.mod.addOfParts fun a => .mk' (fun x => M.descLin (FreydMitchellEmbedding D)
      (fun b => (M.of (FreydMitchellEmbedding D) (f.deg a + b)).comp ((FreydMitchellEmbedding D).map (act a x b _)).hom.toAddMonoidHom) fun b c y hy m => ?_)
      fun x y => linear_ext fun b m => by simp [add a b x x.2 y y.2], ?_⟩
    · simpa [M.smul_of _ hy (show c - b + (f.deg a + b) = f.deg a + c by abel)] using congr((FreydMitchellEmbedding D).map $(comm a b c x x.2 y hy) m)
    · rintro a b _ x hx rfl m
      rw [𝒜.mod.addOfParts_apply _ hx]; simp
  have base s m : ρ (algebraMap X.A _ s) m = f.ring s • m := by
    induction s using X.O.induction with
    | add s t hs ht => simp [hs, ht, add_smul]
    | mem a s hs =>
      induction m using mod_induction with
      | add m n hm hn => simp [hm, hn]
      | of b m => rw [h (𝒜.algebraMap_mem hs) rfl, alg _ _ _ hs, M.smul_of _ (f.map_mem hs) rfl]
  let α : 𝒜.Action f M := by
    refine ⟨{ ρ with map_one' := LinearMap.ext (by simpa using base 1), map_mul' x y := linear_ext fun b m => ?_ }, base, fun hx hm => ?_, fun x r m => ?_⟩
    · change ρ _ _ = ρ x (ρ y _)
      induction x using 𝒜.mod.induction with
      | add s t hs ht => simp [hs, ht, add_mul]
      | mem a x hx =>
        induction y using 𝒜.mod.induction with
        | add s t hs ht => simp [hs, ht, mul_add]
        | mem a' y hy =>
          rw [h hy rfl, h hx rfl, h (b' := f.deg a + (f.deg a' + b)) (SetLike.mul_mem_graded (A := 𝒜.deg) hx hy) (by rw [map_add, add_assoc]), mul _ _ _ x hx y hy]
          simp
    · obtain ⟨m, rfl⟩ := (M.mem_deg _).1 hm
      exact (M.mem_deg _).2 ⟨_, (h hx rfl m).symm⟩
    · change ρ x _ = M.op (FreydMitchellEmbedding D) r (ρ x m)
      induction x using 𝒜.mod.induction with
      | add s t hs ht => simp [hs, ht]
      | mem a x hx =>
        induction m using mod_induction with
        | add m n hm hn => simp [hm, hn]
        | of b m => simp [h hx rfl]
  exact ⟨α, fun a b x hx => (FreydMitchellEmbedding D).map_injective (by ext m; exact M.of_injective _ _ ((α.of_act hx rfl m).trans (h hx rfl m)))⟩

variable (X U) in
def letter : X.A ⊗[k] U →ₗ[X.A] Poly X U := ((Module.Free.chooseBasis k U).constr k fun i => MonoidAlgebra.single (FreeMonoid.of i) 1).liftBaseChange X.A

theorem letter_basis (x : X.A) (i) : letter X U (x ⊗ₜ Module.Free.chooseBasis k U i) = .single (.of i) x := by
  rw [letter, LinearMap.liftBaseChange_tmul, Module.Basis.constr_basis, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem letter_mem {v} (hv : v ∈ X.constDeg U g) (e : g + δ = l) : letter X U v ∈ polyDeg U δ 1 l := by
  refine constDeg_induction hv (fun x hx u => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
  rw [← (Module.Free.chooseBasis k U).linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum, tmul_sum, map_sum]
  refine sum_mem fun i _ => ?_
  rw [← smul_tmul, letter_basis]
  exact single_mem_polyDeg (Submodule.smul_mem _ _ hx) le_rfl (by simpa)

namespace Level

variable {Q : ℕ} {D : Type} [SmallCategory D] [Abelian D] (L : Level f U δ Q D)

def poly : Poly X U →+* Module.End (FreydMitchellRing D) L.N :=
  MonoidAlgebra.liftNCRingHom L.root (FreeMonoid.lift fun i => L.op (Module.Free.chooseBasis k U i)) fun x w => by
    induction w with
    | one => simp
    | of i => exact L.root_op ..
    | mul v w a b => rw [map_mul]; exact a.mul_right b

theorem poly_single_one (x : X.A) : L.poly (.single 1 x) = L.root x := by simp [poly]

theorem poly_single_cons (x : X.A) (i w) : L.poly (.single (.of i * w) x) = L.op (Module.Free.chooseBasis k U i) * L.poly (.single w x) := by
  simp [poly, (L.root_op _ _).left_comm]

theorem poly_algebraMap (x : X.A) : L.poly (algebraMap X.A _ x) = L.root x := L.poly_single_one x

theorem poly_smul (x : X.A) (F) : L.poly (x • F) = L.root x * L.poly F := by rw [Algebra.smul_def, map_mul, poly_algebraMap]

theorem root_poly (x : X.A) (F) : Commute (L.root x) (L.poly F) := L.poly_algebraMap x ▸ (Algebra.commute_algebraMap_left x F).map L.poly

theorem poly_letter (v) : L.poly (letter X U v) = L.word v := by
  induction v with
  | add v w a b => simp only [map_add, a, b]
  | tmul x u =>
    rw [← (Module.Free.chooseBasis k U).linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum, tmul_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_tmul, letter_basis, ← mul_one (FreeMonoid.of i), poly_single_cons, poly_single_one, word_tmul, L.root_op]

theorem poly_mem {n F} (hF : F ∈ polyDeg U δ n (Q • a + l)) (w) : ∃ w', L.incl (l + g) (f.deg a + b) w' = L.poly F (L.incl g b w) := by
  refine polyDeg_induction hF (fun v h x hx => ?_) fun _ _ ⟨u, a⟩ ⟨v, b⟩ => ⟨u + v, by simp [a, b]⟩
  clear hF h
  induction v using FreeMonoid.inductionOn' generalizing l with
  | one =>
    have := L.root_mem (a := a) (l := l) (x := x) g b w (by simpa using hx)
    rwa [← poly_single_one] at this
  | of_mul i v ih =>
    obtain ⟨u, h⟩ := @ih (l - δ) (by convert hx using 2; simp; module)
    have := L.op_mem (Module.Free.chooseBasis k U i) _ _ u
    rwa [h, ← add_assoc, add_sub_cancel, ← Module.End.mul_apply, ← poly_single_cons] at this

theorem map_poly (L' : Level f U δ Q D) (Φ : L.N →ₗ[FreydMitchellRing D] L'.N) (r : ∀ x n, Φ (L.root x n) = L'.root x (Φ n))
    (o : ∀ u n, Φ (L.op u n) = L'.op u (Φ n)) (F n) : Φ (L.poly F n) = L'.poly F (Φ n) := by
  induction F using MonoidAlgebra.induction_linear with
  | zero => simp
  | add F G a b => simp [a, b]
  | single w x =>
    induction w using FreeMonoid.inductionOn' with
    | one => simp only [poly_single_one, r]
    | of_mul i w ih => simp only [poly_single_cons, Module.End.mul_apply, o, ih]

theorem std_poly (y : Y.A) (F) : Commute (L.std y) (L.poly F) :=
  LinearMap.ext (L.map_poly L _ (fun x => LinearMap.congr_fun (L.std_root y x)) (fun u => LinearMap.congr_fun (L.std_op y u)) F)

end Level

namespace Levels

variable {p : ℕ} {D : ℕ → Type} [∀ e, SmallCategory (D e)] [∀ e, Abelian (D e)] [∀ e, SemiLength (D e)] (L L' : Levels f U δ p D) {c d : X.Form}
  {F G : ℕ → Poly X U}

theorem gives_act {y : Y.A} (h : y ∈ Y.deg (b' - b)) : L.Gives (fun e => (L.level e).std y) ((L.sheaf 0).act b b' y) :=
  ⟨_, fun e w => (L.level e).incl_act w h, rfl⟩

def Divides (c : X.Form) (F : ℕ → Poly X U) (m : (L.sheaf 0).obj b ⟶ (L.sheaf 0).obj b') : Prop :=
  L.Gives (fun e => (L.level e).poly (F e)) (m ≫ L.root c b')

section
variable {L} {m m' : (L.sheaf 0).obj b ⟶ (L.sheaf 0).obj b'}

theorem Divides.expand (h : L.Divides c F m) (d : X.Form) : L.Divides (d * c) (d.val • F) m := by
  obtain ⟨r, k⟩ := exists_root (L := L) (g := c.deg) (g' := (d * c).deg) d.mem rfl b'
  rw [Divides, (L.gives_root _ _).unique ((L.gives_root c b').comp k) fun _ => map_mul .., ← Category.assoc]
  convert h.comp k with e
  exact Level.poly_smul ..

variable [X.Integral] [Fact p.Prime] [CharP k p] {W : Words U δ p} {x : W.B}

theorem exists_divides (h : W.IsFrac x a c F) (e : f.deg a + b = b') : ∃ m : (L.sheaf 0).obj b ⟶ (L.sheaf 0).obj b', L.Divides c F m := by
  subst e
  obtain ⟨n, B⟩ := h.bdd
  obtain ⟨m, k⟩ := add_zero c.deg ▸ exists_gives (L := L) (g := 0) (b := b) fun e => (L.level e).poly_mem (B e)
  have := L.isIso_root h.ne
  exact ⟨m ≫ inv (L.root c _), by rwa [Divides, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

theorem Divides.unique (s : L.Divides c F m) (s' : L.Divides d G m') (h : W.IsFrac x a c F) (h' : W.IsFrac x a d G) : m = m' := by
  obtain ⟨t, n, E⟩ := ((h.expand h'.ne).eq_iff (mul_comm c d ▸ h'.expand h.ne)).1 rfl
  have := L.isIso_root (mul_ne n (mul_ne h'.ne h.ne)) b'
  exact (cancel_mono (L.root (t * (d * c)) b')).1 <|
    Gives.eventually ((s.expand d).expand t) (mul_comm c d ▸ (s'.expand c).expand t) (E.mono fun _ => congrArg _)

variable (L W) in
theorem exists_action : ∃ α : W.Action f (L.sheaf 0), ∀ x a c F b, W.IsFrac x a c F → L.Divides c F (α.act b (f.deg a + b) x) := by
  have (a : X.G) (x : W.B) (b b') : ∃ m : (L.sheaf 0).obj b ⟶ (L.sheaf 0).obj b', f.deg a + b = b' → ∀ {c F}, W.IsFrac x a c F → L.Divides c F m := by
    by_cases h : f.deg a + b = b' ∧ ∃ c F, W.IsFrac x a c F
    · obtain ⟨e, c, F, h⟩ := h
      obtain ⟨m, s⟩ := exists_divides (L := L) h e
      exact ⟨m, fun _ _ _ h' => let ⟨_, s'⟩ := exists_divides (L := L) h' e; s.unique s' h h' ▸ s'⟩
    · exact ⟨0, fun e _ _ k => (h ⟨e, _, _, k⟩).elim⟩
  choose act s using this
  suffices ∃ α : W.Action f (L.sheaf 0), ∀ (a : X.G) (b : Y.G) (x : W.B), x ∈ W.deg a → α.act b (f.deg a + b) x = act a x b (f.deg a + b) by
    obtain ⟨α, e⟩ := this
    exact ⟨α, fun x a c F b h => e a b x h.mem ▸ s _ _ _ _ rfl h⟩
  refine LeafTransversalData.exists_action W.toAlg (L.sheaf 0) act (fun a b x hx y hy => ?_) (fun a a' b x hx y hy => ?_) (fun a b x hx => ?_)
    fun a b b' x hx y hy => ?_
  · obtain ⟨⟨c, F, h⟩, d, G, h'⟩ := Words.exists_isFrac hx, Words.exists_isFrac hy
    have u := h.expand h'.ne
    have v := mul_comm c d ▸ h'.expand h.ne
    refine (s _ _ _ _ rfl (u.add v)).unique ?_ (u.add v) (u.add v)
    rw [Divides, Preadditive.add_comp]
    convert Gives.add (s _ _ b _ rfl u) (s _ _ _ _ rfl v) with e
    exact map_add ..
  · obtain ⟨⟨c, F, h⟩, d, G, h'⟩ := Words.exists_isFrac hx, Words.exists_isFrac hy
    refine (s _ _ _ _ (by rw [map_add, add_assoc]) (h.mul h')).unique ?_ (h.mul h') (h.mul h')
    obtain ⟨n, B⟩ := h.bdd
    obtain ⟨r, k⟩ := exists_gives (L := L) (g := d.deg) (g' := (c * d).deg) (b := f.deg a' + b) fun e => (L.level e).poly_mem (B e)
    rw [Divides, Category.assoc, Gives.unique (show L.Divides (c * d) _ _ from mul_comm d c ▸ (s _ _ _ _ rfl h).expand d) ((L.gives_root d _).comp k)
      fun e => (Level.poly_smul ..).trans (Level.root_poly ..), ← Category.assoc]
    convert Gives.comp (s _ _ b _ rfl h') k with e
    exact map_mul ..
  · have h := (Words.IsFrac.one (W := W)).smul hx (add_zero _)
    rw [← Algebra.algebraMap_eq_smul_one] at h
    refine (s _ _ _ _ rfl h).unique ?_ h h
    rw [Divides]
    convert (L.gives_act (b := b) (b' := f.deg a + b) (by simpa using f.map_mem hx)).comp (L.gives_root 1 _) with e
    simp [Level.poly_smul, ← Level.root_pow]
  · obtain ⟨c, F, h⟩ := Words.exists_isFrac hx
    have := L.isIso_root h.ne
    obtain ⟨r, k⟩ := exists_gives (L := L) (g := c.deg) (b := f.deg a + b) (b' := f.deg a + b') fun e w => (L.level e).std_mem (y := y) _ w (by simpa)
    rw [← cancel_mono (L.root c _), Category.assoc, Category.assoc,
      ((L.gives_act (y := y) (by simpa)).comp (L.gives_root c _)).unique ((L.gives_root c _).comp k) fun e => ((L.level e).std_root ..).symm, ← Category.assoc _ _ r]
    exact ((L.gives_act hy).comp (s _ _ _ _ rfl h)).unique (Gives.comp (s _ _ _ _ rfl h) k) fun e => ((L.level e).std_poly ..).symm

end

variable [X.Integral] [Fact p.Prime] [CharP k p]

def action : (words U δ p).Action f (L.sheaf 0) := (L.exists_action _).choose

variable {L L'} {x : (words U δ p).B}

theorem divides (h : (words U δ p).IsFrac x a c F) (e : f.deg a + b = b') : L.Divides c F (L.action.act b b' x) :=
  e ▸ (L.exists_action _).choose_spec _ _ _ _ _ h

theorem gives_word {v : ℕ → X.A ⊗[k] U} (h : (words U δ p).IsFrac x a c fun e => letter X U (v e)) (e : f.deg a + b = b') :
    L.Gives (fun e => (L.level e).word (v e)) (L.action.act b b' x ≫ L.root c b') := by
  simpa only [Divides, Level.poly_letter] using divides (L := L) h e

theorem action_map {φ : ∀ e, (L.level e).sheaf 0 ⟶ (L'.level e).sheaf 0} (h : ∀ e, (L.level e).IsHom (L'.level e) (φ e)) (x m) :
    (L.map L' φ).el (L.action.ρ x m) = L'.action.ρ x ((L.map L' φ).el m) := by
  induction x using (words U δ p).mod.induction with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | mem a x hx =>
  induction m using mod_induction with
  | add m n hm hn => simp only [map_add, hm, hn]
  | of b m =>
  suffices L.action.act b (f.deg a + b) x ≫ (L.map L' φ).app _ = (L.map L' φ).app _ ≫ L'.action.act _ _ x by
    rw [← L.action.of_act hx rfl, modMap_of, modMap_of, ← L'.action.of_act hx rfl, ← ModuleCat.comp_apply, ← Functor.map_comp, this, Functor.map_comp]; rfl
  obtain ⟨c, F, fr⟩ := Words.exists_isFrac hx
  choose Φ i mem r o using h
  choose ψ j using fun e => Level.exists_map (Φ e ∘ₗ (L.level e).incl c.deg (f.deg a + b)) (mem e _ _)
  have key {b'} {m : (L.sheaf 0).obj b' ⟶ _} {m' T T'} (s : L.Gives T m) (s' : L'.Gives T' m') (h : ∀ e n, Φ e (T e n) = T' e (Φ e n)) :
      m ≫ L.lim L' ψ = (L.map L' φ).app b' ≫ m' := by
    obtain ⟨⟨u, s, rfl⟩, v, s', rfl⟩ := s, s'
    rw [map_app, lim_comp, lim_comp]
    exact congrArg _ (funext fun e => Level.hom_ext fun w => by simp [j, s e _, s' e _, i, h])
  have := L'.isIso_root fr.ne
  rw [← cancel_mono (L'.root c _), Category.assoc, Category.assoc, ← key (L.gives_root c _) (L'.gives_root c _) fun e => r e _, ← Category.assoc]
  exact key (divides fr rfl) (divides fr rfl) fun e => Level.map_poly _ _ _ (r e) (o e) _

end Levels

end RamanujanBound.LeafTransversalData
