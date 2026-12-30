import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.Fractions
import Gln.GaussianModel.Ramanujan.Sheaf.SaturatedModules

noncomputable section

namespace RamanujanBound.Start.Coefficients

open CategoryTheory Filter TensorProduct Variety GrMod LeafTransversalData

variable {k : Type} [Field k] {X : Variety k} {U : Type} [AddCommGroup U] [Module k U] {δ l l' n : X.G} {p : ℕ} {D : ℕ → Type}
  [∀ e, SmallCategory (D e)] [∀ e, Abelian (D e)] [∀ e, SemiLength (D e)] {L : Levels (.id X) U δ p D} {R : ℕ → Type} [∀ e, Ring (R e)]
  [∀ e, Algebra k (R e)] (A : Coefficients L R) (N : X.Mod)

structure Seen where
  S : Type
  [ring : Ring S]
  [algebra : Algebra X.A S]
  κ : (∀ e, X.A ⊗[k] R e) →ₐ[X.A] S
  Ψ : Module.End X.A (L.sheaf 0).el →ₐ[X.A] Module.End X.A N
  saturated : X.SaturatedOn .univ N
  central (x : X.A) (φ : S) : Commute (κ (powers p R x)) φ
  vanish {l t v u} : A.Frac l t v u → κ v = 0 → Ψ u = 0

attribute [instance] Seen.ring Seen.algebra

namespace Seen

variable {A N} (V : A.Seen N) {t t' c : X.Form} {φ φ' : V.S} {f f' : Module.End X.A N}

def Rep (l : X.G) (t : X.Form) (φ : V.S) (f : Module.End X.A N) : Prop := ∃ v u, A.Frac l t v u ∧ V.κ v = φ ∧ V.Ψ u = f

def Acts (l : X.G) (t : X.Form) (φ : V.S) (f : Module.End X.A N) : Prop :=
  ∀ y : X.Point, ∃ s : X.Form, s.val ∉ y.ideal ∧ V.Rep (s.deg + l) t (V.κ (powers p R s.val) * φ) (s.val • f)

theorem acts {v u} (h : A.Frac l t v u) : V.Acts l t (V.κ v) (V.Ψ u) := fun y => ⟨1, y.ideal.one_notMem, v, u, by simpa, by simp⟩

variable {V}

theorem Rep.unique (h : V.Rep l t φ f) (h' : V.Rep l t φ f') : f = f' := by
  obtain ⟨⟨v, u, a, rfl, rfl⟩, v', u', b, e, rfl⟩ := h, h'
  obtain ⟨w, c⟩ := A.exists_frac (v := v' - v) a.ne fun e => sub_mem (b.mem e) (a.mem e)
  rw [b.unique (a.add c) (by simp), map_add, V.vanish c (by rw [map_sub, e, sub_self]), add_zero]

variable [X.Integral]

theorem Rep.smul {s : X.Form} (h : V.Rep (s.deg + l) t (V.κ (powers p R s.val) * φ) f) (r : X.Form) :
    V.Rep ((r * s).deg + l) t (V.κ (powers p R (r * s).val) * φ) (r.val • f) := by
  obtain ⟨v, u, a, e, rfl⟩ := h
  exact ⟨_, _, a.smul r (add_assoc ..).symm, by simp [e, mul_assoc], map_smul ..⟩

theorem Rep.agree {s r : X.Form} (h : V.Rep (s.deg + l) t (V.κ (powers p R s.val) * φ) f)
    (h' : V.Rep (r.deg + l) t (V.κ (powers p R r.val) * φ) f') (m : N) : r.val • f m = s.val • f' m :=
  LinearMap.congr_fun ((h.smul r).unique (mul_comm s r ▸ h'.smul s)) m

theorem exists_acts [IsNoetherianRing X.A] (ht : t.val ∉ X.torsion X.A) (h : ∀ y : X.Point, ∃ (s : X.Form) (v : _), s.val ∉ y.ideal ∧
    (∀ e, v e ∈ X.constDeg (R e) (p ^ e • (s.deg + l) + t.deg)) ∧ V.κ v = V.κ (powers p R s.val) * φ) : ∃ f, V.Acts l t φ f := by
  choose s v hs mem e using h
  choose u a using fun y => A.exists_frac ht (mem y)
  have r (y) : V.Rep _ t _ _ := ⟨_, _, a y, e y, rfl⟩
  have z : X.Avoids .univ s := fun y _ => ⟨y, hs y⟩
  choose f hf using fun m => V.saturated.glue' s (fun y => V.Ψ (u y) m) z fun x y => (r y).agree (r x) m
  refine ⟨⟨⟨f, fun m n => V.saturated.cancel z fun y => by simp [hf]⟩, fun c m => V.saturated.cancel z fun y => ?_⟩,
    fun y => ⟨s y, hs y, _, _, a y, e y, LinearMap.ext fun m => (hf m y).symm⟩⟩
  exact (hf ..).trans (by rw [map_smul, ← hf]; exact smul_comm ..)

namespace Acts

theorem unique (h : V.Acts l t φ f) (h' : V.Acts l t φ' f') (e : φ = φ') : f = f' := LinearMap.ext fun m => V.saturated.eq fun y _ => by
  obtain ⟨s, hs, a⟩ := h y
  obtain ⟨r, hr, b⟩ := h' y
  exact ⟨r * s, y.isPrime.mul_notMem hr hs, by
    rw [Form.val_mul, mul_smul, mul_comm, mul_smul]; exact a.agree (f' := r.val • f') (e ▸ b) m⟩

theorem mul (h : V.Acts l t φ f) (h' : V.Acts l' t' φ' f') (e : l + l' = n) (hc : t * t' = c) : V.Acts n c (φ * φ') (f * f') := fun y => by
  obtain ⟨s, hs, v, u, a, b, c⟩ := h y
  obtain ⟨r, hr, v', u', a', b', c'⟩ := h' y
  refine ⟨s * r, y.isPrime.mul_notMem hs hr, _, _, a.mul a' (by rw [← e, Form.deg_mul]; abel) hc, ?_, by rw [map_mul, c, c', smul_mul_smul_comm]; rfl⟩
  rw [map_mul, b, b', (V.central r.val φ).symm.mul_mul_mul_comm]; simp

theorem one (ht : t.val ∉ X.torsion X.A) : V.Acts 0 t (t.val • 1) 1 := by
  simpa only [map_one, Algebra.algebraMap_eq_smul_one, map_smul] using V.acts (Frac.self ht)

theorem eq (h : V.Acts l t φ f) (h' : V.Acts l t' φ' f') (e : t'.val • φ = t.val • φ') : f = f' := by
  obtain ⟨_, -, _, _, a, -⟩ := h X.generic
  obtain ⟨_, -, _, _, b, -⟩ := h' X.generic
  exact (h.mul (one b.ne) (add_zero l) rfl).unique (h'.mul (one a.ne) (add_zero l) (mul_comm ..)) (by simpa using e)

theorem commute (h : V.Acts l t φ f) (h' : V.Acts l' t' φ' f') (e : Commute φ φ') : Commute f f' :=
  (h.mul h' rfl rfl).unique (h'.mul h (add_comm ..) (mul_comm ..)) e

theorem smul (h : V.Acts 0 t φ f) (s : X.Form) : V.Acts s.deg t (V.κ (powers p R s.val) * φ) (s.val • f) := by
  simpa using (V.acts ((Frac.self one_ne).smul s (add_zero _))).mul h (add_zero _) (one_mul t)

omit [X.Integral]

theorem mem_deg (h : V.Acts 0 t φ f) (deg : ∀ l, ∀ u ∈ (L.sheaf 0).el.homDeg (L.sheaf 0).el l, V.Ψ u ∈ N.homDeg N l) {m} (hm : m ∈ N.deg n) :
    f m ∈ N.deg n := V.saturated.mem_deg fun y _ => by
  obtain ⟨s, hs, v, u, a, -, c⟩ := h y
  exact ⟨s, hs, by simpa [c, add_comm] using deg _ u a.mem_homDeg _ _ hm⟩

theorem commute_op (h : V.Acts l t φ f) (r) : Commute f (V.Ψ ((L.sheaf 0).op _ r).hom) := LinearMap.ext fun m => V.saturated.eq fun y _ => by
  obtain ⟨s, hs, v, u, a, -, c⟩ := h y
  exact ⟨s, hs, by simpa [c] using LinearMap.congr_fun ((a.commute_op r).map V.Ψ) m⟩

end Acts

end Seen

end RamanujanBound.Start.Coefficients
