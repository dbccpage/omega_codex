import Gln.GaussianModel.Ramanujan.Laminations.Theta.MapsFromRoots
import Gln.GaussianModel.Ramanujan.Laminations.Germs.Restriction
import Gln.GaussianModel.Ramanujan.Sheaf.SaturatedModules
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FlatOn

noncomputable section

namespace RamanujanBound.Variety

open TensorProduct

variable {k : Type} [Field k] {X Y : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {f : Map Y X} {N N' : Y.Mod} {R : Type} [AddCommGroup R]
  [Module k R] {p n : ℕ} [Fact p.Prime] [CharP k p]

variable (C) in
structure Covering.Patch where
  T : C.Piece
  J : Ideal X.A
  [homog : X.Homog J]
  base : X.zeros J ⊆ T.base

attribute [instance] Covering.Patch.homog

theorem SaturatedOn.eq_of_base {M : Type} [AddCommGroup M] [Module Y.A M] (S : Y.SaturatedOn .univ M) (f : Map Y X) {m m' : M}
    (h : ∀ x : X.Point, ∃ s : X.Form, s.val ∉ x.ideal ∧ f.ring s.val • m = f.ring s.val • m') : m = m' :=
  S.eq fun y _ => let ⟨s, n, e⟩ := h (f.pt y); ⟨f.form s, mt (f.mem_pt s.mem).2 n, e⟩

namespace Covering.Patch

variable (P : C.Patch)

structure Carries (f : Map Y X) (N : Y.Mod) : Prop where
  saturated : Y.SaturatedOn .univ N
  kills {a : X.A} (m : N) : a ∈ P.J → f.ring a • m = 0

variable (p n) in
def Frac (σ : C.Germs (X.A ⊗[k] R)) (y : X.A) (a : X.A ⊗[k] R) : Prop :=
  y ^ p ^ n • σ - C.toGerms a ∈ C.vanish _ P.T (P.J.map (X.frobenius p n).ring)

variable (p n) in
def Has (σ : C.Germs (X.A ⊗[k] R)) : Prop := ∀ x : X.Point, ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ a, P.Frac p n σ s.val a

variable {P} {σ τ : C.Germs (X.A ⊗[k] R)} {y : X.A} {a a' : X.A ⊗[k] R}

theorem Frac.smul (h : P.Frac p n σ y a) (z : X.A) : P.Frac p n (z • σ) y (z • a) := by
  have := Submodule.smul_mem _ z h
  rwa [smul_sub, smul_comm, ← map_smul] at this

theorem Frac.mul (h : P.Frac p n σ y a) (z : X.A) : P.Frac p n σ (z * y) (z ^ p ^ n • a) := by
  have := Submodule.smul_mem _ (z ^ p ^ n) h
  rwa [smul_sub, ← mul_smul, ← mul_pow, ← map_smul] at this

theorem Frac.add (h : P.Frac p n σ y a) (h' : P.Frac p n τ y a') : P.Frac p n (σ + τ) y (a + a') := by
  rw [Frac, smul_add, map_add, add_sub_add_comm]; exact add_mem h h'

theorem frac_toGerms : P.Frac p n (C.toGerms a) 1 a := by rw [Frac, one_pow, one_smul, sub_self]; exact zero_mem _

theorem has_toGerms : P.Has p n (C.toGerms a) := fun x => ⟨1, x.ideal.one_notMem, _, frac_toGerms⟩

theorem Has.smul (h : P.Has p n σ) (z : X.A) : P.Has p n (z • σ) := fun x => let ⟨s, n, _, e⟩ := h x; ⟨s, n, _, e.smul z⟩

theorem Has.both (h : P.Has p n σ) (h' : P.Has p n τ) (x : X.Point) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ a a', P.Frac p n σ s.val a ∧ P.Frac p n τ s.val a' := by
  obtain ⟨s, hs, a, e⟩ := h x
  obtain ⟨t, ht, a', e'⟩ := h' x
  exact ⟨t * s, x.isPrime.mul_notMem ht hs, _, _, e.mul _, by rw [mul_comm]; exact e'.mul s.val⟩

theorem Has.add (h : P.Has p n σ) (h' : P.Has p n τ) : P.Has p n (σ + τ) := fun x => let ⟨s, n, _, _, e, e'⟩ := h.both h' x; ⟨s, n, _, e.add e'⟩

variable [X.Projective] {g : X.G}

variable (P p n) in
theorem exists_frac (h : σ ∈ C.formal (X.const R) g) (x : X.Point) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ a ∈ X.constDeg R (p ^ n • s.deg + g), P.Frac p n σ s.val a := by
  obtain ⟨s, i, o⟩ := exists_form x.relevant
  have b : X.zeros (P.J.map (X.frobenius p n).ring) ⊆ P.T.base := by simpa using P.base
  obtain ⟨m, a, -, e⟩ := exists_numerator (M := X.const R) flatOn_of_flat b h (Ideal.le_radical i)
  obtain ⟨z, d⟩ := dvd_pow_self (s.val ^ m) (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  refine ⟨s ^ m, mt (x.isPrime.mem_of_pow_mem m) o, _, (X.const R).proj_mem _ (z • a),
    numerator_proj (M := X.const R) flatOn_of_flat b h (X.pow_mem (s ^ m).mem _) ?_⟩
  have := Submodule.smul_mem _ z e
  rwa [smul_sub, ← mul_smul, mul_comm, ← d, ← map_smul] at this

theorem has_of_mem (h : σ ∈ C.formal (X.const R) g) : P.Has p n σ := fun x => let ⟨s, o, a, _, e⟩ := P.exists_frac p n h x; ⟨s, o, a, e⟩

end Covering.Patch

def Map.RootLinear (f : Map Y X) (Q : ℕ) (φ : X.A →+ N) : Prop := ∀ y x, φ (y ^ Q * x) = f.ring y • φ x

variable (f p n R N) in
structure RootAction where
  ρ : R →+ N →ₗ[Y.A] N
  ρ_smul (c : k) (r : R) (m : N) : ρ (c ^ p ^ n • r) m = f.ring (algebraMap k X.A c) • ρ r m
  ρ_mem (r : R) {b : Y.G} {m : N} : m ∈ N.deg b → ρ r m ∈ N.deg b

namespace RootAction

open Covering Patch

variable [PerfectField k] (α : RootAction f N R p n) {φ ψ : X.A →+ N} {σ τ : C.Germs (X.A ⊗[k] R)} {y : X.A} {a : X.A ⊗[k] R}

open Classical in
def word (φ : X.A →+ N) : X.A ⊗[k] R →+ N :=
  if h : f.RootLinear (p ^ n) φ then liftAddHom ((LinearMap.toAddMonoidHom'.comp α.ρ).flip.comp φ) fun c x r => by
    obtain ⟨c, rfl⟩ := (bijective_iterateFrobenius k p n).2 c
    change α.ρ r (φ (c ^ p ^ n • x)) = α.ρ (c ^ p ^ n • r) (φ x)
    rw [Algebra.smul_def, map_pow, h, α.ρ_smul, map_smul]
  else 0

variable (h : f.RootLinear (p ^ n) φ)

section
include h

theorem word_tmul (x r) : α.word φ (x ⊗ₜ r) = α.ρ r (φ x) := by rw [word, dite_eq_left h]; rfl

theorem word_pow (y : X.A) (a) : α.word φ (y ^ p ^ n • a) = f.ring y • α.word φ a := by
  induction a with
  | add _ _ a b => simp only [smul_add, map_add, a, b]
  | tmul x r => rw [smul_tmul', α.word_tmul h, α.word_tmul h, smul_eq_mul, h, map_smul]

end

def value (P : C.Patch) (φ : X.A →+ N) (σ : C.Germs (X.A ⊗[k] R)) : N := Classical.epsilon fun m => ∀ y a, P.Frac p n σ y a → f.ring y • m = α.word φ a

variable [X.Projective] [IsNoetherianRing Y.A] {P P' : C.Patch} (c : P.Carries f N)
include h c

theorem word_eq {a'} (e : P.Frac p n σ y a) (e' : P.Frac p n σ y a') : α.word φ a = α.word φ a' := by
  have v := sub_mem e' e
  rw [sub_sub_sub_cancel_left, ← map_sub, toGerms_mem_vanish_iff (by simpa using P.base), mem_torsion_iff_forms] at v
  refine c.saturated.eq_of_base f fun x => (v x).imp fun s ⟨o, z⟩ => ⟨o, ?_⟩
  obtain ⟨t, d⟩ := dvd_pow_self s.val (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  rw [← sub_eq_zero, ← smul_sub, ← map_sub, ← α.word_pow h, d, mul_comm, mul_smul]
  refine Submodule.smul_induction_on (Submodule.smul_mem _ t ((Submodule.Quotient.mk_eq_zero _).1 z)) (fun j m a _ => ?_) (by simp +contextual)
  induction m using Submodule.span_induction generalizing a with
  | zero => simp
  | add _ _ _ _ u v => rw [add_smul, map_add, u _ trivial, v _ trivial, add_zero]
  | smul _ _ _ u => rw [smul_eq_mul, mul_comm, mul_smul, u _ trivial]
  | mem _ m => obtain ⟨j, m, rfl⟩ := m; rw [frobenius_ring, α.word_pow h, c.kills _ m]

theorem smul_value (H : P.Has p n σ) (e : P.Frac p n σ y a) : f.ring y • α.value P φ σ = α.word φ a := by
  have two {y z a b} (e : P.Frac p n σ y a) (e' : P.Frac p n σ z b) : f.ring z • α.word φ a = f.ring y • α.word φ b := by
    simp only [← α.word_pow h]; exact α.word_eq h c (e.mul z) (mul_comm y z ▸ e'.mul y)
  choose s o b E using H
  obtain ⟨m, M⟩ := c.saturated.glue' (fun x => f.form (s x)) (fun x => α.word φ (b x))
    (fun y _ => ⟨f.pt y, mt (f.mem_pt (s _).mem).2 (o _)⟩) fun i j => two (E j) (E i)
  refine Classical.epsilon_spec (p := fun m => ∀ y a, P.Frac p n σ y a → f.ring y • m = α.word φ a) ⟨m, fun y a e => ?_⟩ y a e
  exact c.saturated.eq_of_base f fun x => ⟨s x, o x, by rw [two e (E x), ← M x, smul_comm]; rfl⟩

theorem value_toGerms (a) : α.value P φ (C.toGerms a) = α.word φ a := by simpa using α.smul_value h c has_toGerms (frac_toGerms (a := a))

theorem value_add (H : P.Has p n σ) (H' : P.Has p n τ) : α.value P φ (σ + τ) = α.value P φ σ + α.value P φ τ :=
  c.saturated.eq_of_base f fun x => (H.both H' x).imp fun s ⟨o, a, a', e, e'⟩ => ⟨o, by
    rw [smul_add, α.smul_value h c H e, α.smul_value h c H' e', α.smul_value h c (H.add H') (e.add e'), map_add]⟩

theorem value_pow (H : P.Has p n σ) (y : X.A) : α.value P φ (y ^ p ^ n • σ) = f.ring y • α.value P φ σ :=
  c.saturated.eq_of_base f fun x => (H x).imp fun s ⟨o, a, e⟩ => ⟨o, by
    rw [smul_comm _ (f.ring y), α.smul_value h c H e, α.smul_value h c (H.smul _) (e.smul _), α.word_pow h]⟩

theorem add_value (h' : f.RootLinear (p ^ n) ψ) (H : P.Has p n σ) : α.value P (φ + ψ) σ = α.value P φ σ + α.value P ψ σ := by
  have l : f.RootLinear (p ^ n) (φ + ψ) := fun y x => by simp [h y, h' y]
  refine c.saturated.eq_of_base f fun x => (H x).imp fun s ⟨o, a, e⟩ => ⟨o, ?_⟩
  rw [smul_add, α.smul_value h c H e, α.smul_value h' c H e, α.smul_value l c H e]; clear e
  induction a with
  | add _ _ a b => simp only [map_add, a, b, add_add_add_comm]
  | tmul x r => simp [α.word_tmul, h, h', l]

theorem value_mulLeft (H : P.Has p n σ) (z : X.A) : α.value P (φ.comp (.mulLeft z)) σ = α.value P φ (z • σ) := by
  have l : f.RootLinear (p ^ n) (φ.comp (.mulLeft z)) := fun y x => by simp [mul_left_comm z, h y]
  refine c.saturated.eq_of_base f fun x => (H x).imp fun s ⟨o, a, e⟩ => ⟨o, ?_⟩
  rw [α.smul_value l c H e, α.smul_value h c (H.smul z) (e.smul z)]; clear e
  induction a with
  | add _ _ a b => simp only [smul_add, map_add, a, b]
  | tmul x r => simp [α.word_tmul, h, l, smul_tmul']

theorem map_value (β : RootAction f N' R p n) (c' : P'.Carries f N') {γ : Γ} (t : P'.T ≤ γ • P.T) (j : P.J ≤ P'.J) (u : N →ₗ[Y.A] N') {l : R →ₗ[k] R}
    (hu : ∀ r m, u (α.ρ r m) = β.ρ (l r) (u m)) (H : P.Has p n σ) (E : C.shift γ σ = C.mapGerms (l.baseChange X.A) σ) :
    u (α.value P φ σ) = β.value P' (u.toAddMonoidHom.comp φ) σ := by
  have h' : f.RootLinear (p ^ n) (u.toAddMonoidHom.comp φ) := fun y x => by simp [h y]
  have move {y a} (e : P.Frac p n σ y a) : P'.Frac p n σ y (l.baseChange X.A a) := vanish_mono t (Ideal.map_mono j) <| by
    have := mapGerms_mem_vanish (l.baseChange X.A) e
    rw [map_sub, map_smul, ← E] at this
    exact shift_mem_vanish.1 this
  refine c'.saturated.eq_of_base f fun x => (H x).imp fun s ⟨o, a, e⟩ => ⟨o, ?_⟩
  rw [← map_smul, α.smul_value h c H e, β.smul_value h' c' (fun x => (H x).imp fun _ ⟨o, _, e⟩ => ⟨o, _, move e⟩) (move e)]; clear e
  induction a with
  | add _ _ a b => simp only [map_add, a, b]
  | tmul x r => simp [word_tmul, h, h', hu]

theorem comm_value (u : N →ₗ[Y.A] N) (hu : ∀ r m, u (α.ρ r m) = α.ρ r (u m)) (H : P.Has p n σ) :
    u (α.value P φ σ) = α.value P (u.toAddMonoidHom.comp φ) σ :=
  α.map_value h c α c (γ := 1) (by simp) le_rfl u (l := .id) hu H (by simp)

omit h

theorem exists_root {g δ : X.G} {b : Y.G} (h : f.IsRoot (p ^ n) N g b φ) (m : σ ∈ C.formal (X.const R) δ) :
    ∃ ψ, f.IsRoot (p ^ n) N (δ + g) b ψ ∧ ∀ z : X.A, ψ z = α.value P φ (z • σ) := by
  have H : P.Has p n σ := has_of_mem m
  refine ⟨.mk' (fun z => α.value P φ (z • σ)) fun y z => by rw [add_smul, α.value_add h.mul c (H.smul y) (H.smul z)],
    ⟨fun y x => ?_, fun {l z} hz => c.saturated.mem_deg fun y _ => ?_, fun {l z} hz no => c.saturated.eq_of_base f fun x => ?_⟩, fun _ => rfl⟩
  · simp only [AddMonoidHom.mk'_apply, mul_smul, α.value_pow h.mul c (H.smul x)]
  · obtain ⟨s, o, a, d, e⟩ := P.exists_frac p n (smul_mem_formal hz m) (f.pt y)
    refine ⟨f.form s, mt (f.mem_pt s.mem).2 o, ?_⟩
    rw [Map.form_val, AddMonoidHom.mk'_apply, α.smul_value h.mul c (H.smul z) e, Map.form_deg, add_left_comm, ← map_add]
    refine constDeg_induction d (fun x hx r => ?_) fun _ _ a b => by rw [(α.word φ).map_add]; exact add_mem a b
    rw [α.word_tmul h.mul]; exact α.ρ_mem r (h.mem (by convert hx using 2; module))
  · obtain ⟨s, o, a, d, e⟩ := P.exists_frac p n (smul_mem_formal hz m) x
    refine ⟨s, o, ?_⟩
    rw [AddMonoidHom.mk'_apply, α.smul_value h.mul c (H.smul z) e, smul_zero]
    refine constDeg_induction d (fun x hx r => ?_) (by simp +contextual)
    rw [α.word_tmul h.mul, h.zero hx fun e c => no (e - s.deg) (by linear_combination (norm := module) c), map_zero]

end RootAction

end RamanujanBound.Variety
