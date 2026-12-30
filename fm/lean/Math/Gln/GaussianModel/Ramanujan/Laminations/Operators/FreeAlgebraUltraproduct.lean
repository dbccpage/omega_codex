import Gln.GaussianModel.Ramanujan.Laminations.Operators.Defs
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces
import Gln.GaussianModel.Ramanujan.Variety.Smooth.AbsoluteFrobenius

noncomputable section

namespace RamanujanBound.LeafTransversalData

open Filter Variety

variable {k : Type} [Field k] (X : Variety k)

private theorem exists_sum {K : Type} [Ring K] (P : X.G → AddSubgroup K) [SetLike.GradedMonoid P] :
    ∃ (B : Type) (_ : Ring B) (o : ∀ g, P g →+ B) (v : B →+* K), (∀ g x, v (o g x) = x) ∧ (∃ z, o 0 z = 1) ∧
      (∀ g h x y, ∃ z, o (g + h) z = o g x * o h y) ∧ (∀ Q : B → Prop, (∀ g x, Q (o g x)) → (∀ x y, Q x → Q y → Q (x + y)) → ∀ x, Q x) ∧
      ∀ g, ∃ π : B →+ B, ∀ h x, π (o h x) = if h = g then o h x else 0 := by
  refine ⟨DirectSum X.G fun g => P g, inferInstance, DirectSum.of fun g => P g, DirectSum.coeRingHom P, DirectSum.coeRingHom_of P, ⟨_, rfl⟩,
    fun g h x y => ⟨_, (DirectSum.of_mul_of (A := fun g => P g) x y).symm⟩, fun Q a b x => DirectSum.induction_on x (by simpa using a 0 0) a b,
    fun g => ⟨(DirectSum.of _ g).comp (DFinsupp.evalAddMonoidHom (β := fun g => P g) g), fun h x => ?_⟩⟩
  change DirectSum.of (fun g => P g) g (DirectSum.of (fun g => P g) h x g) = _
  obtain rfl | n := eq_or_ne h g
  · simp
  · simp [DirectSum.of_eq_of_ne _ _ _ n.symm, n]

theorem exists_alg {K : Type} [Ring K] (P : X.G → AddSubgroup K) [SetLike.GradedMonoid P] (φ : X.A →+* K) (c : ∀ a g, ∀ z ∈ P g, Commute (φ a) z)
    (h : ∀ g, ∀ a ∈ X.deg g, φ a ∈ P g) :
    ∃ (𝒜 : X.Alg) (v : 𝒜.B →+* K), (∀ a, v (algebraMap X.A _ a) = φ a) ∧ ∀ g, Set.BijOn v (𝒜.deg g) (P g) := by
  obtain ⟨B, _, o, v, vo, one, mul, ind, proj⟩ := exists_sum X P
  have inj (g) {x y} : (∃ a, o g a = x) → (∃ b, o g b = y) → v x = v y → x = y := by
    rintro ⟨a, rfl⟩ ⟨b, rfl⟩ e
    rw [vo, vo] at e
    rw [Subtype.ext e]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : X.A →+* B, ∀ {g a} (ha : a ∈ X.deg g), ψ a = o g ⟨φ a, h g a ha⟩ := by
    let u (g) : X.deg g →+ P g := .mk' (fun a => ⟨φ a, h g a a.2⟩) fun _ _ => Subtype.ext (map_add φ _ _)
    obtain ⟨ψ, e⟩ : ∃ ψ : X.A →+ B, ∀ {g a} (ha : a ∈ X.deg g), ψ a = o g ⟨φ a, h g a ha⟩ :=
      ⟨X.O.addOfParts fun g => (o g).comp (u g), X.O.addOfParts_apply _⟩
    have m a b : ψ (a * b) = ψ a * ψ b := by
      induction a using X.O.induction with
      | add a b ha hb => simp only [add_mul, map_add, ha, hb]
      | mem g a ha =>
        induction b using X.O.induction with
        | add a b ha hb => simp only [mul_add, map_add, ha, hb]
        | mem l b hb => rw [e ha, e hb, e (X.mul_mem ha hb rfl)]; exact inj (g + l) ⟨_, rfl⟩ (mul ..) (by simp [vo])
    exact ⟨⟨⟨⟨ψ, (e X.one_mem).trans (inj 0 ⟨_, rfl⟩ one (by simp [vo]))⟩, m⟩, ψ.map_zero, ψ.map_add⟩, e⟩
  have central a : ∀ x : B, ψ a * x = x * ψ a := by
    refine ind _ (fun l x => ?_) fun x y hx hy => by rw [mul_add, add_mul, hx, hy]
    induction a using X.O.induction with
    | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]
    | mem g a ha => rw [hψ ha]; exact inj _ (mul ..) (add_comm l g ▸ mul ..) (by simpa [vo] using (c a _ _ x.2).eq)
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra X.A B, algebraMap X.A B = ψ := ⟨ψ.toAlgebra' central, rfl⟩
  obtain ⟨_, _⟩ : ∃ _ : Algebra k B, IsScalarTower k X.A B := letI := Algebra.compHom B (algebraMap k X.A); ⟨this, .of_algebraMap_eq fun _ => rfl⟩
  obtain ⟨deg, mem⟩ : ∃ deg : X.G → Submodule k B, ∀ {g x}, x ∈ deg g ↔ ∃ z, o g z = x := by
    refine ⟨fun g => ⟨AddMonoidHom.mrange (o g), fun a _ ⟨x, e⟩ => ?_⟩, .rfl⟩
    have m := SetLike.algebraMap_mem_graded X.deg a
    have := mul 0 g ⟨_, h _ _ m⟩ x
    rwa [← hψ m, zero_add, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, e] at this
  have mon : SetLike.GradedMonoid deg := { one_mem := mem.2 one, mul_mem := by simp only [mem]; rintro g h _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact mul g h x y }
  have int : DirectSum.IsInternal deg :=
    isInternal_of_proj (Submodule.eq_top_iff'.2 (ind _ (fun g x => Submodule.mem_iSup_of_mem g (mem.2 ⟨x, rfl⟩)) fun _ _ => add_mem))
      fun g => (proj g).imp fun _ k h _ m => by obtain ⟨x, rfl⟩ := mem.1 m; exact k h x
  let _ : GradedAlgebra deg := { mon, int.chooseDecomposition with }
  refine ⟨⟨B, deg, fun ha => mem.2 ⟨_, (hψ ha).symm⟩⟩, v, fun a => ?_, fun g =>
    ⟨fun _ m => ?_, fun _ a _ b => inj g (mem.1 a) (mem.1 b), fun x hx => ⟨_, mem.2 ⟨⟨x, hx⟩, rfl⟩, vo ..⟩⟩⟩
  · induction a using X.O.induction with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mem g a ha => exact (congrArg v (hψ ha)).trans (vo ..)
  · obtain ⟨x, rfl⟩ := mem.1 m
    exact Set.mem_of_eq_of_mem (vo g x) x.2

variable (U : Type) [AddCommGroup U] [Module k U]

abbrev Poly : Type := MonoidAlgebra X.A (FreeMonoid (Module.Free.ChooseBasisIndex k U))

variable {X}

def polyDeg (δ : X.G) (n : ℕ) (g : X.G) : AddSubgroup (Poly X U) where
  carrier := {F | ∀ w, F.coeff w ∈ X.deg (g - w.length • δ) ∧ (n < w.length → F.coeff w = 0)}
  zero_mem' := by simp
  add_mem' a b w := ⟨add_mem (a w).1 (b w).1, fun l => by simp [(a w).2 l, (b w).2 l]⟩
  neg_mem' a w := by simpa using a w

variable {U} {δ g h l a b : X.G} {m n : ℕ}

theorem single_mem_polyDeg {x : X.A} (hx : x ∈ X.deg h) {w : FreeMonoid _} (l : w.length ≤ n) (e : h + w.length • δ = g) :
    .single w x ∈ polyDeg U δ n g := fun v => by
  obtain rfl | ne := eq_or_ne v w
  · simp [← e, hx, l.not_gt]
  · simp [ne]

@[elab_as_elim] theorem polyDeg_induction {P : Poly X U → Prop} {F} (hF : F ∈ polyDeg U δ n g)
    (single : ∀ w : FreeMonoid _, w.length ≤ n → ∀ x ∈ X.deg (g - w.length • δ), P (.single w x)) (add : ∀ F G, P F → P G → P (F + G)) : P F := by
  rw [← F.sum_coeff_single]
  exact Finset.sum_induction _ P add (by simpa using single 1 (by simp) 0 (zero_mem _)) fun w h =>
    single w (not_lt.1 (mt (hF w).2 (Finsupp.mem_support_iff.1 h))) _ (hF w).1

theorem mul_mem_polyDeg {F G} (hF : F ∈ polyDeg U δ m g) (hG : G ∈ polyDeg U δ n h) (e : g + h = l) : F * G ∈ polyDeg U δ (m + n) l := by
  refine polyDeg_induction hF (fun v hv x hx => ?_) fun _ _ a b => by rw [add_mul]; exact add_mem a b
  refine polyDeg_induction hG (fun w hw y hy => ?_) fun _ _ a b => by rw [mul_add]; exact add_mem a b
  rw [MonoidAlgebra.single_mul_single]
  exact single_mem_polyDeg (X.mul_mem hx hy rfl) (by simp; omega) (by rw [← e, FreeMonoid.length_mul]; module)

theorem smul_mem_polyDeg {x : X.A} {F} (hx : x ∈ X.deg g) (hF : F ∈ polyDeg U δ n h) (e : g + h = l) : x • F ∈ polyDeg U δ n l :=
  fun w => ⟨X.mul_mem hx (hF w).1 (by rw [← e]; abel), fun l => by simp [(hF w).2 l]⟩

theorem polyDeg_mono (l : m ≤ n) : polyDeg U δ m g ≤ polyDeg U δ n g := fun _ h w => ⟨(h w).1, fun k => (h w).2 (l.trans_lt k)⟩

def Bounded (δ : X.G) (p : ℕ) (a g : X.G) (F : ℕ → Poly X U) : Prop := ∃ n, ∀ e, F e ∈ polyDeg U δ n (p ^ e • a + g)

namespace Bounded

variable {p : ℕ} {F G : ℕ → Poly X U} {x : X.A}

theorem zero : Bounded δ p a g (0 : ℕ → Poly X U) := ⟨0, fun _ => zero_mem _⟩

theorem one : Bounded δ p 0 0 (1 : ℕ → Poly X U) := ⟨0, fun _ => single_mem_polyDeg X.one_mem le_rfl (by simp)⟩

theorem add : Bounded δ p a g F → Bounded δ p a g G → Bounded δ p a g (F + G) := fun ⟨m, h⟩ ⟨n, h'⟩ =>
  ⟨max m n, fun e => add_mem (polyDeg_mono le_sup_left (h e)) (polyDeg_mono le_sup_right (h' e))⟩

theorem neg (h : Bounded δ p a g F) : Bounded δ p a g (-F) := h.imp fun _ h e => neg_mem (h e)

theorem mul : Bounded δ p a g F → Bounded δ p b h G → Bounded δ p (a + b) (g + h) (F * G) := fun ⟨_, h⟩ ⟨_, h'⟩ =>
  ⟨_, fun e => mul_mem_polyDeg (h e) (h' e) (by module)⟩

theorem smul (H : Bounded δ p a g F) (hx : x ∈ X.deg h) (e : h + g = l) : Bounded δ p a l (x • F) :=
  H.imp fun _ H n => smul_mem_polyDeg hx (H n) (by rw [← e]; abel)

theorem pow_smul (H : Bounded δ p a g F) (hx : x ∈ X.deg b) : Bounded δ p (b + a) g fun e => x ^ p ^ e • F e :=
  H.imp fun _ H n => smul_mem_polyDeg (X.pow_mem hx _) (H n) (by module)

end Bounded

variable [X.Integral]

theorem mul_ne {s t : X.Form} (hs : s.val ∉ X.torsion X.A) (ht : t.val ∉ X.torsion X.A) : (s * t).val ∉ X.torsion X.A :=
  Ideal.IsPrime.mul_notMem inferInstance hs ht

theorem one_ne : (1 : X.Form).val ∉ X.torsion X.A := Ideal.one_notMem _

variable (X U) in
structure Fractions where
  K : Type
  [ring : Ring K]
  [algebra : Algebra X.A K]
  ι : (ℕ → Poly X U) →ₐ[X.A] K
  bijective {c : X.Form} : c.val ∉ X.torsion X.A → Function.Bijective fun z : K => c.val • z
  eq_zero {F} : ι F = 0 ↔ ∃ t : X.Form, t.val ∉ X.torsion X.A ∧ ∀ᶠ e in atTop, t.val • F e = 0

attribute [instance] Fractions.ring Fractions.algebra

private theorem exists_fractions {A : Type} [CommRing A] (S : Submonoid A) (R : Type) [Ring R] [Algebra A R] :
    ∃ (K : Type) (_ : Ring K) (_ : Algebra A K) (ι : (ℕ → R) →ₐ[A] K), (∀ c ∈ S, Function.Bijective fun z : K => c • z) ∧
      ∀ F, ι F = 0 ↔ ∃ t ∈ S, ∀ᶠ e in atTop, t • F e = 0 := by
  let G := Germ (atTop : Filter ℕ) R
  let _ : Algebra A G := .ofModule (fun c x y => Germ.inductionOn₂ x y fun x y => congrArg Germ.ofFun (smul_mul_assoc c x y))
    fun c x y => Germ.inductionOn₂ x y fun x y => congrArg Germ.ofFun (mul_smul_comm c x y)
  let j : (ℕ → R) →ₐ[A] G := .mk' (Germ.coeRingHom _) fun _ _ => rfl
  refine ⟨TensorProduct A (Localization S) G, inferInstance, inferInstance, Algebra.TensorProduct.includeRight.comp j, fun c h => ?_, fun F => ?_⟩
  · exact (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (TensorProduct.mk A (Localization S) G 1) (⟨c, h⟩ : S))
  · refine (IsLocalizedModule.eq_zero_iff S (TensorProduct.mk A (Localization S) G 1)).trans ?_
    exact ⟨fun ⟨t, h⟩ => ⟨t, t.2, Germ.coe_eq.1 h⟩, fun ⟨t, m, h⟩ => ⟨⟨t, m⟩, Germ.coe_eq.2 h⟩⟩

instance : Nonempty (Fractions X U) := by
  obtain ⟨K, _, _, ι, b, z⟩ := exists_fractions X.generic.forms (Poly X U)
  refine ⟨K, ι, fun h => b _ ⟨_, X.generic_ideal ▸ h, rfl⟩, fun {F} => ?_⟩
  rw [z, ← X.generic_ideal]
  exact ⟨fun ⟨_, ⟨t, h, e⟩, k⟩ => ⟨t, h, e ▸ k⟩, fun ⟨t, h, k⟩ => ⟨_, ⟨t, h, rfl⟩, k⟩⟩

private theorem exists_hom {A R K : Type} [CommRing A] [Ring R] [Algebra A R] [Ring K] [Algebra A K] (ι : (ℕ → R) →ₐ[A] K) (u : ℕ → A →+* A) :
    ∃ φ : A →+* K, (∀ x F, φ x * ι F = ι fun e => u e x • F e) ∧ ∀ x F, φ x * ι F = ι F * φ x :=
  ⟨ι.toRingHom.comp (.pi fun e => (algebraMap A R).comp (u e)), fun _ _ => (map_mul ι ..).symm.trans (congrArg ι (funext fun _ => (Algebra.smul_def ..).symm)),
    fun _ F => (map_mul ι ..).symm.trans (.trans (congrArg ι (funext fun e => Algebra.commutes _ (F e))) (map_mul ι ..))⟩

variable (U δ) (p : ℕ) [Fact p.Prime] [CharP k p]

structure Words extends X.Alg where
  fr : Fractions X U
  v : B →+* fr.K
  v_algebraMap (x : X.A) (F) : v (algebraMap X.A B x) * fr.ι F = fr.ι fun e => x ^ p ^ e • F e
  bijOn (a : X.G) : Set.BijOn v (deg a) {z | ∃ (c : X.Form) (F : _), c.val ∉ X.torsion X.A ∧ Bounded δ p a c.deg F ∧ c.val • z = fr.ι F}

def Fractions.deg (K : Fractions X U) (a : X.G) : AddSubgroup K.K where
  carrier := {z | ∃ (c : X.Form) (F : _), c.val ∉ X.torsion X.A ∧ Bounded δ p a c.deg F ∧ c.val • z = K.ι F}
  zero_mem' := ⟨1, 0, one_ne, .zero, by rw [smul_zero, map_zero]⟩
  neg_mem' := fun ⟨c, F, h, b, e⟩ => ⟨c, -F, h, b.neg, by rw [smul_neg, map_neg, e]⟩
  add_mem' := fun ⟨c, F, h, b, e⟩ ⟨d, G, h', b', e'⟩ => ⟨c * d, _, mul_ne h h', (b.smul d.mem (add_comm ..)).add (b'.smul c.mem rfl), by
    rw [map_add, map_smul, map_smul, ← e, ← e', Form.val_mul]; module⟩

instance (K : Fractions X U) : SetLike.GradedMonoid (K.deg U δ p) where
  one_mem := ⟨1, 1, one_ne, .one, (one_smul ..).trans (map_one _).symm⟩
  mul_mem := fun _ _ _ _ ⟨c, F, h, b, e⟩ ⟨d, G, h', b', e'⟩ => ⟨c * d, _, mul_ne h h', b.mul b', by rw [map_mul, ← e, ← e', smul_mul_smul_comm]; rfl⟩

instance : Nonempty (Words U δ p) := by
  obtain ⟨K⟩ : Nonempty (Fractions X U) := inferInstance
  obtain ⟨φ, mul, comm⟩ := exists_hom K.ι (frob X.A p)
  refine (exists_alg X (K.deg U δ p) φ (fun x g z ⟨c, F, h, _, e⟩ => (K.bijective h).1 ?_) fun g x hx => ?_).elim
    fun 𝒜 ⟨v, e, b⟩ => ⟨𝒜, K, v, fun x => e x ▸ mul x, b⟩
  · simp only [← mul_smul_comm c.val _ z, ← smul_mul_assoc c.val z, e, comm]
  · have b := (Bounded.one (U := U) (δ := δ) (p := p)).pow_smul hx
    rw [add_zero] at b
    exact ⟨1, _, one_ne, b, .trans (by simp) (mul x 1)⟩

@[irreducible] def words : Words U δ p := Classical.arbitrary _

namespace Words

variable {U δ p} (W : Words U δ p) {x y : W.B} {c d : X.Form} {F G : ℕ → Poly X U}

structure IsFrac (x : W.B) (a : X.G) (c : X.Form) (F : ℕ → Poly X U) : Prop where
  mem : x ∈ W.deg a
  ne : c.val ∉ X.torsion X.A
  bdd : Bounded δ p a c.deg F
  eq : c.val • W.v x = W.fr.ι F

theorem exists_div (h : c.val ∉ X.torsion X.A) (b : Bounded δ p a c.deg F) : ∃ x, W.IsFrac x a c F := by
  obtain ⟨z, e⟩ := (W.fr.bijective h).2 (W.fr.ι F)
  obtain ⟨x, m, rfl⟩ := (W.bijOn a).surjOn ⟨c, F, h, b, e⟩
  exact ⟨x, m, h, b, e⟩

variable {W}

theorem exists_isFrac (m : x ∈ W.deg a) : ∃ c F, W.IsFrac x a c F := let ⟨c, F, h, b, e⟩ := (W.bijOn a).mapsTo m; ⟨c, F, m, h, b, e⟩

namespace IsFrac

theorem zero (h : c.val ∉ X.torsion X.A) : W.IsFrac 0 a c 0 := ⟨zero_mem _, h, .zero, by simp⟩

theorem one : W.IsFrac 1 0 1 1 := ⟨SetLike.one_mem_graded _, one_ne, .one, by simp⟩

theorem add (h : W.IsFrac x a c F) (h' : W.IsFrac y a c G) : W.IsFrac (x + y) a c (F + G) :=
  ⟨add_mem h.mem h'.mem, h.ne, h.bdd.add h'.bdd, by simp [h.eq, h'.eq]⟩

theorem neg (h : W.IsFrac x a c F) : W.IsFrac (-x) a c (-F) := ⟨neg_mem h.mem, h.ne, h.bdd.neg, by simp [h.eq]⟩

theorem sub (h : W.IsFrac x a c F) (h' : W.IsFrac y a c G) : W.IsFrac (x - y) a c (F - G) := by simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {ι : Type*} {x : ι → W.B} {F : ι → _} (n : c.val ∉ X.torsion X.A) (s : Finset ι) (h : ∀ i, W.IsFrac (x i) a c (F i)) :
    W.IsFrac (∑ i ∈ s, x i) a c (∑ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero n
  | cons i s _ k => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i).add k

theorem mul (h : W.IsFrac x a c F) (h' : W.IsFrac y b d G) : W.IsFrac (x * y) (a + b) (c * d) (F * G) :=
  ⟨SetLike.mul_mem_graded h.mem h'.mem, mul_ne h.ne h'.ne, h.bdd.mul h'.bdd, by rw [map_mul, map_mul, ← h.eq, ← h'.eq, smul_mul_smul_comm]; rfl⟩

theorem smul (h : W.IsFrac x a c F) {s : X.A} (hs : s ∈ X.deg b) (e : b + a = l) : W.IsFrac (s • x) l c fun e => s ^ p ^ e • F e :=
  ⟨W.mod.smul_mem' hs h.mem e, h.ne, e ▸ h.bdd.pow_smul hs, by
    rw [Algebra.smul_def s, map_mul, ← mul_smul_comm, h.eq, W.v_algebraMap]⟩

theorem expand (h : W.IsFrac x a c F) (n : d.val ∉ X.torsion X.A) : W.IsFrac x a (d * c) (d.val • F) :=
  ⟨h.mem, mul_ne n h.ne, h.bdd.smul d.mem rfl, by rw [map_smul, ← h.eq]; exact mul_smul ..⟩

theorem eq_iff (h : W.IsFrac x a c F) (h' : W.IsFrac y a c G) :
    x = y ↔ ∃ t : X.Form, t.val ∉ X.torsion X.A ∧ ∀ᶠ e in atTop, t.val • F e = t.val • G e := by
  rw [← (W.bijOn a).injOn.eq_iff h.mem h'.mem, ← (W.fr.bijective h.ne).1.eq_iff, h.eq, h'.eq, ← sub_eq_zero, ← map_sub, W.fr.eq_zero]
  simp [smul_sub, sub_eq_zero]

theorem unique (h : W.IsFrac x a c F) (h' : W.IsFrac y a c G) (e : ∀ᶠ e in atTop, F e = G e) : x = y :=
  (h.eq_iff h').2 ⟨1, one_ne, e.mono fun _ => congrArg _⟩

end IsFrac

theorem exists_common {ι : Type*} [Finite ι] {x : ι → W.B} {a : ι → X.G} (m : ∀ i, x i ∈ W.deg (a i)) :
    ∃ (c : X.Form) (F : ι → _), c.val ∉ X.torsion X.A ∧ ∀ i, W.IsFrac (x i) (a i) c (F i) := by
  classical
  have := Fintype.ofFinite ι
  choose c F h using fun i => exists_isFrac (m i)
  have n (s : Finset ι) : (∏ i ∈ s, c i).val ∉ X.torsion X.A :=
    Finset.prod_induction c (fun c => c.val ∉ X.torsion X.A) (fun _ _ => mul_ne) one_ne fun i _ => (h i).ne
  exact ⟨∏ i, c i, fun i => (∏ j ∈ Finset.univ.erase i, c j).val • F i, n _, fun i =>
    Finset.prod_erase_mul _ c (Finset.mem_univ i) ▸ (h i).expand (n _)⟩

end Words

end RamanujanBound.LeafTransversalData
