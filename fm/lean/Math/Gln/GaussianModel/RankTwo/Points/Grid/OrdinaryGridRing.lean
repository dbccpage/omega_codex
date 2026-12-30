import Gln.GaussianModel.RankTwo.Points.Grid.OneVariableJets

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations Filter Topology TensorProduct Function
open Module (finrank End)

structure Side (n : ℕ) where
  (ℓ d : ℕ)
  pt : Fin n → ℕ

variable {n e : ℕ} {p : RayPrime} {a b : Side n}

variable (e p a) in
structure Side.Good : Prop where
  level : ∃ k : ℕ, a.ℓ = (p : ℕ) ^ k
  le : a.d ≤ a.ℓ * e
  inj : Injective fun r => (a.pt r : ZMod p)

theorem Side.Good.pos (h : a.Good e p) : 0 < a.ℓ := let ⟨_, e⟩ := h.level; e ▸ pow_pos p.2.pos _

theorem Side.Good.fermat (h : a.Good e p) (y : ZMod p) : y ^ a.ℓ = y := have := Fact.mk p.2; let ⟨_, e⟩ := h.level; e ▸ ZMod.pow_card_pow y

theorem isUnit_pow_sub_pow {A : Type} [CommRing A] [Algebra (LocalRingAtPrime p) A] {u x : A} {y c d d' l m : ℕ} (h : (u - y) ^ d = 0) (k : (x - c) ^ d' = 0)
    (ne : (y : ZMod p) ^ l ≠ (c : ZMod p) ^ m) : IsUnit (u ^ l - x ^ m) := by
  have nil {u y : A} {d} (h : (u - y) ^ d = 0) (l : ℕ) : IsNilpotent (u ^ l - y ^ l) := ⟨d, zero_dvd_iff.1 (h ▸ pow_dvd_pow_of_dvd (sub_dvd_pow_sub_pow ..) d)⟩
  convert (Commute.isNilpotent_sub (.all ..) (nil h l) (nil k m)).isUnit_add_right_of_commute
    ((LocalRingAtPrime.isUnit_int (p := p) (m := y ^ l - c ^ m) (by simpa [sub_eq_zero])).map (algebraMap _ A)) (.all ..) using 1
  simp; ring

section
variable {V : Type} [AddCommGroup V] [Module (LocalRingAtPrime p) V] {Z : Fin n → Fin n → Submodule (LocalRingAtPrime p) V}

variable (e p a b Z) in
structure Net where
  row : a.Good e p
  col : b.Good e p
  ne (r c) : (a.pt r : ZMod p) ≠ b.pt c
  T : Fin n → Fin n → Type
  [commRing (r c) : CommRing (T r c)]
  [algebra (r c) : Algebra (LocalRingAtPrime p) (T r c)]
  (t u x : ∀ r c, T r c)
  t_mul (r c) : t r c * (u r c ^ a.ℓ - x r c ^ b.ℓ) = (p : ℕ)
  u_pow (r c) : (u r c - a.pt r) ^ a.d = 0
  x_pow (r c) : (x r c - b.pt c) ^ b.d = 0
  iso (r c) : Jet p (a.pt r) a.d ⊗[LocalRingAtPrime p] Jet p (b.pt c) b.d ≃ₐ[LocalRingAtPrime p] T r c
  iso_u (r c) : iso r c (Jet.var .. ⊗ₜ 1) = u r c
  iso_x (r c) : iso r c (1 ⊗ₜ Jet.var ..) = x r c
  eval (r c) : V →ₗ[LocalRingAtPrime p] T r c
  mem_ring {f} : f ∈ ring (LocalRingAtPrime p) a.ℓ b.ℓ e t u x ↔ ∃ v, (eval · · v) = f
  ker_eval (r c) : (eval r c).ker = Z r c

namespace Net
attribute [instance] commRing algebra
variable (N : Net e p a b Z)

instance (r c) : Module.Free (LocalRingAtPrime p) (N.T r c) := .of_equiv (N.iso r c).toLinearEquiv
instance (r c) : Module.Finite (LocalRingAtPrime p) (N.T r c) := .equiv (N.iso r c).toLinearEquiv

@[simp] theorem finrank_eq (r c) : finrank (LocalRingAtPrime p) (N.T r c) = a.d * b.d := by simp [← (N.iso r c).toLinearEquiv.finrank_eq]

theorem isUnit (r c) : IsUnit (N.u r c ^ a.ℓ - N.x r c ^ b.ℓ) :=
  isUnit_pow_sub_pow (p := p) (N.u_pow r c) (N.x_pow r c) (by simpa [N.row.fermat, N.col.fermat] using N.ne r c)

theorem mem_ring_at {α : Type} (r c : α → Fin n) {f : ∀ k, N.T (r k) (c k)} :
    f ∈ ring (LocalRingAtPrime p) a.ℓ b.ℓ e (fun k => N.t (r k) (c k)) (fun _ => N.u ..) (fun _ => N.x ..) ↔ ∃ v, ∀ k, N.eval _ _ v = f k := by
  have := map_ring (R := LocalRingAtPrime p) (l := a.ℓ) (m := b.ℓ) (e := e) (t := N.t) (u := N.u) (x := N.x) <|
    AlgHom.pi fun k => (Pi.evalAlgHom (LocalRingAtPrime p) (N.T (r k)) (c k)).comp (Pi.evalAlgHom _ (fun r => ∀ c, N.T r c) (r k))
  refine (SetLike.ext_iff.1 this f).symm.trans ?_
  simp only [Submodule.mem_map, N.mem_ring, exists_exists_eq_and]; exact exists_congr fun _ => funext_iff

theorem adjoin_eq (r c) : Algebra.adjoin (LocalRingAtPrime p) {N.u r c, N.x r c} = ⊤ := top_unique fun f _ => by
  obtain ⟨f, rfl⟩ := (N.iso r c).surjective f
  exact Jet.tensor_mem (U := (Algebra.adjoin ..).toSubmodule) (N.iso r c).toAlgHom (fun _ _ _ _ => by
    simp only [AlgEquiv.coe_toAlgHom, N.iso_u, N.iso_x]
    exact Subalgebra.mul_mem _ (pow_mem (Algebra.subset_adjoin (by simp)) _) (pow_mem (Algebra.subset_adjoin (by simp)) _)) f

theorem surjective (r c) : Surjective (N.eval r c) := fun f => by
  obtain ⟨f, rfl⟩ := (N.iso r c).surjective f
  refine Jet.tensor_mem (U := (N.eval r c).range) (N.iso r c).toAlgHom (fun i h j k => ?_) f
  simpa [N.iso_u, N.iso_x] using (N.mem_ring_at (α := Unit) (fun _ => r) fun _ => c).1
    (Grid.mem_ring 0 (a := i) (b := j) (by simpa using h.le.trans N.row.le) (by simpa using k.le.trans N.col.le))

def swap : Net e p b a fun c r => Z r c where
  row := N.col
  col := N.row
  ne c r := (N.ne r c).symm
  T c r := N.T r c
  t := -fun c r => N.t r c
  u c r := N.x r c
  x c r := N.u r c
  t_mul c r := by rw [← N.t_mul]; simp; ring
  u_pow c r := N.x_pow r c
  x_pow c r := N.u_pow r c
  iso c r := (Algebra.TensorProduct.comm ..).trans (N.iso r c)
  iso_u c r := N.iso_x r c
  iso_x c r := N.iso_u r c
  eval c r := N.eval r c
  mem_ring {f} := by
    have := map_ring (R := LocalRingAtPrime p) (l := a.ℓ) (m := b.ℓ) (e := e) (t := N.t) (u := N.u) (x := N.x) <|
      AlgHom.pi fun c => AlgHom.pi fun r => (Pi.evalAlgHom (LocalRingAtPrime p) (N.T r) c).comp (Pi.evalAlgHom _ (fun r => ∀ c, N.T r c) r)
    rw [ring_swap]; refine (SetLike.ext_iff.1 this f).symm.trans ?_
    simp only [Submodule.mem_map, N.mem_ring, exists_exists_eq_and]; rfl
  ker_eval c r := N.ker_eval r c

end Net

theorem exists_net [Module.Free (LocalRingAtPrime p) V] [Module.Finite (LocalRingAtPrime p) V] (row : a.Good e p) (col : b.Good e p) (ne : ∀ r c, (a.pt r : ZMod p) ≠ b.pt c)
    (le : n * a.d * (n * b.d) ≤ finrank (LocalRingAtPrime p) V) : ∃ Z : _ → _ → Submodule _ V, Nonempty (Net e p a b Z) := by
  obtain ⟨T, _, _, ⟨φ⟩⟩ : ∃ (T : Fin n → Fin n → Type) (_ : ∀ r c, CommRing (T r c)) (_ : ∀ r c, Algebra (LocalRingAtPrime p) (T r c)),
      Nonempty (∀ r c, Jet p (a.pt r) a.d ⊗[LocalRingAtPrime p] Jet p (b.pt c) b.d ≃ₐ[LocalRingAtPrime p] T r c) :=
    ⟨fun r c => Jet p (a.pt r) a.d ⊗[LocalRingAtPrime p] Jet p (b.pt c) b.d, inferInstance, inferInstance, ⟨fun _ _ => .refl⟩⟩
  have free r c := Module.Free.of_equiv (φ r c).toLinearEquiv; have finite r c := Module.Finite.equiv (φ r c).toLinearEquiv
  let u r c := (φ r c).toAlgHom.comp Algebra.TensorProduct.includeLeft (Jet.var ..)
  let x r c := (φ r c).toAlgHom.comp Algebra.TensorProduct.includeRight (Jet.var ..)
  have hu r c : (u r c - a.pt r) ^ a.d = 0 := by rw [← map_natCast (algebraMap (LocalRingAtPrime p) (T r c))]; exact Jet.map_var_pow _
  have hx r c : (x r c - b.pt c) ^ b.d = 0 := by rw [← map_natCast (algebraMap (LocalRingAtPrime p) (T r c))]; exact Jet.map_var_pow _
  choose t ht using fun r c => exists_eq_mul_left_of_dvd ((isUnit_pow_sub_pow (p := p) (l := a.ℓ) (m := b.ℓ) (hu r c) (hx r c)
    (by simpa [row.fermat, col.fermat] using ne r c)).dvd (a := ((p : ℕ) : T r c)))
  obtain ⟨g, o⟩ := exists_surjective (R := LocalRingAtPrime p) (V := V) (T := ∀ r c, T r c) (by simp [Module.finrank_pi_fintype, ← fun r c => (φ r c).toLinearEquiv.finrank_eq]; linarith)
  have := range_onto_of_le (U := ring _ a.ℓ b.ℓ e t u x) g fun v _ => o v
  exact ⟨_, ⟨row, col, ne, T, t, u, x, fun r c => (ht r c).symm, hu, hx, φ, fun _ _ => rfl, fun _ _ => rfl,
    fun r c => .proj c ∘ₗ .proj r ∘ₗ onto V (ring _ a.ℓ b.ℓ e t u x), (SetLike.ext_iff.1 this _).symm, fun _ _ => rfl⟩⟩

end

variable {B : Base} (V : B.J → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module (LocalRingAtPrime (B.p j)) (V j)] {row col : B.J → Side n} {ε μ : ℝ}

variable (row col ε μ) in
structure Plot where
  Z (r c : Fin n) (j) : Submodule (LocalRingAtPrime (B.p j)) (V j)
  net : ∀ᶠ j in B.𝒱, Nonempty (Net (B.nat (2 * ε) j) (B.p j) (row j) (col j) (Z · · j))
  pos : 0 < ε
  ratio_row : Tendsto (fun j => ((row j).d / (row j).ℓ / B.N j : ℝ)) B.𝒱 (𝓝 ε)
  ratio_col : Tendsto (fun j => ((col j).d / (col j).ℓ / B.N j : ℝ)) B.𝒱 (𝓝 ε)
  ratio : Tendsto (fun j => (((row j).d * (col j).d : ℕ) / finrank (LocalRingAtPrime (B.p j)) (V j) : ℝ)) B.𝒱 (𝓝 μ)

variable {V} in
def Plot.swap (P : Plot V row col ε μ) : Plot V col row ε μ :=
  ⟨fun c r => P.Z r c, P.net.mono fun _ => .map .swap, P.pos, P.ratio_col, P.ratio_row, by simpa only [mul_comm] using P.ratio⟩

@[simp] theorem Plot.swap_Z (P : Plot V row col ε μ) (c r) : P.swap.Z c r = P.Z r c := rfl

end RankTwoForms.Points.Grid
