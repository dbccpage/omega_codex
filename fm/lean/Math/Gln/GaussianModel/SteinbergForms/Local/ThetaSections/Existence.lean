import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.AdelicFrames
import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.Defs

noncomputable section
namespace SteinbergForms.Local
open Abelian LocalThetaSections Filter Topology Maass Set
open SteinbergRankThree.Half (Cl)
open Fintype (card)
open scoped Matrix Kronecker ComplexOrder

def contra {n : ℕ} {K : Type} [CommRing K] : GL (Fin n) K →* GL (Fin n) K :=
  MonoidHom.toHomUnits ⟨⟨fun b => b⁻¹.1ᵀ, by simp⟩, fun _ _ => by simp only [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]⟩
theorem val_contra {n : ℕ} {K : Type} [CommRing K] (b : GL (Fin n) K) : (contra b).1 = b⁻¹.1ᵀ := rfl
@[simp] theorem contra_contra {n : ℕ} {K : Type} [CommRing K] (b : GL (Fin n) K) : contra (contra b) = b := rfl

variable [Datum] [SteinbergRankThree.Datum]

namespace Choice
variable (c : Choice) (σ : Scale) {G G' : (Full D)ˣ} {L L' : Matrix Abelian.Ix Abelian.Ix ℂ} {k k' : ℕ} {ε : ℝ}

variable (G L k) in
structure Data where
  Λ : Submodule ℤ D
  [lattice : Λ.IsLattice ℚ]
  Λ_eq : Λ = c.lat G k
  Q : Matrix Abelian.Ix (Local.Ix n Others) ℂ_[ℓ]
  coord : c.setup.Coord (c.frame G k) Q
  Z : Atlas (point ∅) c.num c.setup.curve Λ Q
  S : System Z σ L
attribute [instance] Data.lattice

theorem nonempty_data (G k) (p : L.PosDef) (r : L ∈ Submodule.span ℝ {H | (point ∅).Rational H}) : Nonempty (c.Data σ G L k) :=
  let ⟨Q, q, ⟨Z⟩⟩ := (c.framed G k).exists_atlas; (nonempty_system Z σ p r).map fun S => ⟨_, rfl, Q, q, Z, S⟩

variable {c σ}

def Data.fn (x : c.Data σ G L k) (a : D) (i : σ) (u : Fin (x.S.dim i)) (y : Pt (Local.Ix n Others)) : ℂ_[ℓ] := x.S.fn (site x.Λ a) i u (lin (down _ k).1 y)

theorem Data.cong (x : c.Data σ G L k) (x' : c.Data σ G' L' k') (δ : Dˣ) (wide : ∀ d, d ∈ c.wide (c.away G') ↔ d * δ ∈ c.wide (c.away G)) (p : 0 < ε)
    (close : Close (point ∅) ((mulHom ∅ 1 δ (.inl rfl)).cls L) L' ε) {J : Type} [Finite J] {s s' : J → D} (near : ∀ j, s' j * δ - s j ∈ c.wide (c.away G))
    {U U'} {C K f : ℝ} {ν ν' : J → ℝ} {ρ ρ' : J → σ → Type} {a : ∀ j i, Matrix (ρ j i) _ Cl} {a' : ∀ j i, Matrix (ρ' j i) _ Cl} (one : 1 ≤ C) (factor : 1 ≤ f)
    (r : ∀ j, Reads (columns Others U) C K (ν j) (x.fn (s j)) (a j)) (r' : ∀ j, Reads (columns Others U') C K (ν' j) (x'.fn (s' j)) (a' j))
    (h : ∀ s ∈ Icc (2 * f * C) K, Periodic k' (U' s) ∧ Bdd (U' s) ∧ U' s ⊆ act (contra ((c.𝔭.full.glAt G')⁻¹ * c.𝔭.unitMat δ * c.𝔭.full.glAt G)).1 '' U (s / f - C)) {M θ : ℝ} :
    0 < θ → θ + 6 * M * C ≤ K → (∀ j, ν' j ≤ 0 ∨ ν j ≤ M ∧ ν' j ≤ M ∧ θ + 6 * M * C ≤ (ν j / f - ν' j) * K) → Cong θ (6 * M * C) ε a a' := by
  obtain ⟨_, rfl, Q, q, Z, S⟩ := x
  obtain ⟨_, rfl, Q', q', Z', S'⟩ := x'
  have rest {g g'} (δ : D) (h : ∀ d ∈ c.wide g', d * δ ∈ c.wide g) : ∃ N : Matrix Others Others _, (∀ i j, ‖N i j‖ ≤ 1) ∧ ∀ d, N *ᵥ c.rest g' d = c.rest g (d * δ) := by
    choose N i e using fun j => (c.rest_spec g').span ((Pi.evalAddMonoidHom _ j).comp ((c.rest g).comp (.mulRight δ)))
      (fun x d => by simpa [act_eq] using congrFun ((c.rest_spec g).linear x (d * δ)) j) fun d m => mem_lev.1 ((c.rest_spec g).int _ (h d m)) j
    exact ⟨N, fun j => mem_lev.1 (i j), fun d => funext (e · d)⟩
  obtain ⟨N, int, e⟩ := rest δ fun d => (wide d).1
  obtain ⟨N', -, e'⟩ := rest (g := c.away G') (g' := c.away G) δ⁻¹.1 (by simp [wide])
  obtain ⟨N, rfl⟩ : IsUnit N := .of_mul_eq_one_right N' <| funext fun j => (c.rest_spec (c.away G')).indep fun d =>
    congrFun (show (N' * N) *ᵥ c.rest _ d = 1 *ᵥ c.rest _ d by rw [← Matrix.mulVec_mulVec, e, e']; simp) j
  generalize hb : (c.𝔭.full.glAt G')⁻¹ * c.𝔭.unitMat δ * c.𝔭.full.glAt G = b at h
  let φ := mulHom ∅ 1 δ (.inl rfl)
  have f (d) : φ.map d = d * δ := by simp [φ]
  let B := down _ k * big ((contra b)⁻¹, N) * (down _ k')⁻¹
  have eq (d) : B.1 *ᵥ c.frame G' k' d = c.frame G k (φ.map d) := by
    have : c.𝔭.mat (d * δ) * (c.𝔭.full.glAt G).1 = c.𝔭.mat d * (c.𝔭.full.glAt G').1 * b.1 := by
      simp only [← hb, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, map_mul, SplitPrime.val_unitMat]
    have : (big ((contra b)⁻¹, N)).1 *ᵥ join (c.entries (c.𝔭.full.glAt G')) (c.rest (c.away G')) d = join (c.entries (c.𝔭.full.glAt G)) (c.rest (c.away G)) (d * δ) := by
      simp only [val_big, join_apply, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, e, Matrix.zero_mulVec, add_zero, zero_add]
      congr 1; ext j
      rw [entries_apply, this, Matrix.mul_apply, show (contra b)⁻¹.1 = b.1ᵀ from rfl]
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
    simp only [B, frame, f, AddMonoidHom.smul_apply, Units.val_mul, inv_down, val_down, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, inv_pow,
      smul_inv_smul₀ (pow_ne_zero _ p_ne), this]
  refine (c.framed G k).compares (c.framed G' k') q q' S S' (φ := φ) (funext f ▸ δ.mulRight_bijective) eq ?_ p close
    (fun j => sub_eq_zero.1 (by rw [← map_sub, f, c.toTame_wide (near j)])) one factor (fun j => (r j).of_lin) (fun j => (r' j).of_lin) fun s o => ?_
  · have z : ∀ᶠ y in 𝓝 0, y ∈ lev (Local.Ix n Others) 0 := tendsto_norm_zero.eventually_le_const one_pos
    filter_upwards [(z.and ((Continuous.tendsto' (f := (B.1 *ᵥ ·)) (by fun_prop) 0 0 (by simp)).eventually z)).comap _] with d h
    rw [c.mem_lat h.1, c.mem_lat (eq d ▸ h.2), f, wide]
  obtain ⟨a, b, l⟩ := h s o
  have pos : 0 < s := lt_of_lt_of_le (by positivity) o.1
  refine ⟨periodic_down (periodic_columns a), bdd_preimage (bdd_columns b pos) _, fun y m => ?_⟩
  simpa only [B, mem_preimage, Units.val_mul, lin_mul, inv_lin] using columns_subset (b := (contra _)⁻¹) (by rwa [inv_inv]) (by linarith [div_le_self pos.le factor]) int m

variable (c σ)

theorem realMat_away (G) : realMat (c.away G).1 = realMat G.1 := by
  change realMat (Alg.map _ G.1) = _
  induction G.1 using Alg.induction with
  | smul r d => ext1 w; simp [realMat, val_realSplit, realSplit_of]
  | add _ _ a b => simp only [map_add, a, b]

theorem torsion_wide (G a) : c.𝔭.addr (CM.torsion G a) * (c.away G).1 - c.𝔭.addr a ∈ c.integers := by simpa using (c.integers_iff.1 (CM.torsion_spec G a)).1

@[irreducible] def data (g : c.𝔭.Addrˣ) (w : ℝ) (k : ℕ) : c.Data σ (c.full g) ((if 0 < w then w else 1) • polar ∅ (realMat g.1)) k :=
  (c.nonempty_data σ _ k ((posDef_polar (holo_far _) (g.isUnit.map _)).smul (by split <;> simp [*])) (polar_real _ _)).some

def sections : Sections σ D c.𝔭.unitAddr (contra.comp c.𝔭.unitMat) where
  R := Others
  dim g w k := (c.data σ g w k).S.dim
  fn g w k a := (c.data σ g w k).fn (CM.torsion (c.full g) a)
  isSystem g w k a := ((c.data σ g w k).S.rational site_tame).isSystem (k := k) <| by
    classical
    have Z := (c.data σ g w k).Z
    rw [← Matrix.square_of_invertible (jacobian Z.ξ) (jacobian Z.ξ') (by simp [← Germ.jacobian_comp, Z.right]) (by simp [← Germ.jacobian_comp, Z.left])]
    exact (c.data σ g w k).S.dim_bounds.imp fun _ h => h.2.mono fun _ h => by simpa using h.1
  far g w k a b o r ν p l := ((c.data σ g w k).S.rational site_tame).far l o p ν
  cong_div ε p := (exists_close p).imp fun h ⟨ph, close⟩ => .intro ph fun {J} _ s => by
    have t : Tendsto c.full (𝓝 1) (𝓝 1) := (c.𝔭.removed.units.symm.continuous.comp (.prodMk_left 1)).tendsto' 1 1 (map_one c.𝔭.removed.units.symm)
    filter_upwards [((continuous_realMat.comp Units.continuous_val).tendsto' 1 1 (map_one _)).eventually close, t.eventually CM.eventually_mul_mem,
      t.eventually (eventually_all.2 fun j => (Continuous.tendsto' (f := fun G : (Full D)ˣ => Alg.of FullAdeleRing (s j) * G.1 - Alg.of FullAdeleRing (s j)) (by fun_prop) 1 0 (by simp)).eventually
        (CM.isOpen_integers.mem_nhds (zero_mem _)))] with u close fix near g δ w w' pw l l' k k' U U' C K _ ν ν' ρ ρ' a a' one factor r r' sub M θ
    replace fix (x) : x * u.1 ∈ c.integers ↔ x ∈ c.integers := by
      obtain ⟨y, a, b⟩ := c.𝔭.removed.exists_full x 0
      replace b : c.𝔭.full.mat y = 0 := b ()
      simpa [c.integers_iff, a, b, show Alg.map _ (c.full u).1 = u.1 from congr($(c.away_full u).1)] using fix y
    have pw' : 0 < w' := by nlinarith
    refine Data.cong _ _ δ (by simp [mem_wide, ← mul_assoc, fix]) p ?_ (fun j => ?_) one factor r r' fun s o =>
      let ⟨a, ⟨_, b, l⟩, h⟩ := sub s o; ⟨a, .of_le b l, by simpa using h⟩
    · have := close (u.isUnit.map realMat) ((c.𝔭.unitAddr δ * g).isUnit.map realMat) pw l l'
      rw [Torus.Hom.cls, Matrix.mul_smul, Matrix.smul_mul, ← Torus.Hom.cls, cls_polar]
      simpa [pw, pw'] using this
    · rw [mem_wide, ← fix]
      convert sub_mem (sub_mem (c.torsion_wide (c.full (c.𝔭.unitAddr δ * g * u)) (s j)) ((fix _).2 (c.torsion_wide (c.full g) (s j)))) (c.integers_iff.1 (near j)).1 using 1
      simp [show Alg.map _ (c.full u).1 = u.1 from congr($(c.away_full u).1)]; noncomm_ring

end Choice
end SteinbergForms.Local
