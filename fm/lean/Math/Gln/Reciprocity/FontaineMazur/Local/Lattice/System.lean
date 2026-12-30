import Gln.Reciprocity.FontaineMazur.Local.Lattice.Defs
import Gln.Reciprocity.FontaineMazur.Local.Lattice.LinesHyperplanes
import Gln.Reciprocity.FontaineMazur.Local.Lattice.ApproximateAutomorphism

noncomputable section

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {T : Sites K Λ} {G : Ground Λ} [Registers G]
  {I J ι : Type} [Fintype ι] [DecidableEq ι] {Q : Classes K ι} {S : Scale I} {S' : Scale J} {R V V' : I → Type}
  [∀ i, CommRing (R i)] [∀ i, Finite (R i)] [∀ i, Fintype (V i)] [∀ i, Fintype (V' i)] {M : I → ℕ} [∀ i, NeZero (M i)]
  {X : ∀ i, Setting T G Q (R i) (M i)} {D D' : ∀ i, Set (Digit (R i) (M i))} {N N' : Bool → ∀ i, Ideal (R i)} {kind : Bool}
  {C : ∀ i, Probe T (V i)} {C' : ∀ i, Probe T (V' i)} {x y x' y' g g' : I → Pt K}
  {Z Z' : ∀ i, G.points.Point (Reg ι (R i) (M i))}

theorem gauge_dist_conj (g : Gauge K) (a b c c' : Pt K) : g.dist (a * c * b) (a * c' * b) = g.dist c c' := by
  rw [Gauge.dist, Gauge.dist, ← mul_assoc, g.len_comm]; congr 1; group

theorem gauge_dist_symm (g : Gauge K) (a b : Pt K) : g.dist a b = g.dist b a := by
  rw [Gauge.dist, ← g.len_inv]; simp [Gauge.dist]

theorem abs_u_sub_le (g : Gauge K) (a b : Pt K) : |b.u - a.u| ≤ g.dist a b := by
  simpa [Gauge.dist, neg_add_eq_sub] using g.abs_u_le (a⁻¹ * b)

theorem Probe.Fits.mono_top {V : Type} [Fintype V] {C : Probe T V} {bad g j a b} (h : C.Fits bad g j a) (le : a ≤ b) : C.Fits bad g j b :=
  fun k v ne => let ⟨p, q, r, s⟩ := h k v ne; ⟨p, q, r.trans (exp_le_exp.2 le), s⟩

theorem tame_central {u : I → ℝ} (h : S.Small fun i => |u i|) : Tame Q S fun i => .central (u i) := ⟨fun _ => one_mem _, h⟩

theorem tame_one : Tame Q S fun _ => 1 := tame_central (u := fun _ => 0) (S.small_const _)

namespace Tame

variable (h : Tame Q S g)
include h

theorem of_eq (e : ∀ i, g i = g' i) : Tame Q S g' := funext e ▸ h

theorem mul (k : Tame Q S g') : Tame Q S fun i => g i * g' i :=
  ⟨fun i => mul_mem (h.mem i) (k.mem i), (h.small.add k.small).mono fun _ => abs_add_le ..⟩

theorem inv : Tame Q S fun i => (g i)⁻¹ := ⟨fun i => inv_mem (h.mem i), by simpa using h.small⟩

theorem pull {p : J → I} (hp : ∀ {f}, S.Small f → S'.Small fun j => f (p j)) : Tame Q S' fun j => g (p j) := ⟨fun _ => h.mem _, hp h.small⟩

theorem comap (p : J → I) : Tame Q (S.comap p) fun j => g (p j) := h.pull (·.comap p)

theorem mild (far : S.Small fun i => (X i).far) : MildMat S fun i => (X i).ρ (g i) :=
  fun j l => ⟨_, far.add (h.small.const_mul Q.exponent), fun i => (X i).norm_le (h.mem i) j l⟩

theorem near (lt : ∀ i, (X i).gauge.dist (g i) (g' i) < 1) : Tame Q S g' :=
  (h.mul (g' := fun i => (g i)⁻¹ * g' i) ⟨fun i => ((X i).near_one (lt i)).1,
    (S.small_const 1).mono fun i => ((X i).gauge.abs_u_le _).trans (lt i).le⟩).of_eq (by simp)

theorem tiny (far : S.Small fun i => (X i).far) (lt : ∀ i, (X i).gauge.dist (g i) (g' i) < 1) (j l : ι) :
    Tiny S M fun i => (X i).ρ (g' i) j l - (X i).ρ (g i) j l := by
  have k i := (X i).near_one (lt i)
  convert tiny_sum fun m => Tiny.mul (e := fun i => ((X i).ρ ((g i)⁻¹ * g' i) - 1) m l)
    ⟨fun i => ((k i).2 m l).1, _, far, fun i => ((k i).2 m l).2⟩ (h.mild far j m) using 2 with i
  rw [← Matrix.mul_apply, Matrix.mul_sub, ← (X i).map_mul (h.mem i) (k i).1]; simp

theorem maps_trace (far : S.Small fun i => (X i).far) (lt : ∀ i, (X i).gauge.dist (g i) (g' i) < 1)
    (m : S.Maps (fun i => scale ((X i).ρ (g' i)).trace) D D') : S.Maps (fun i => scale ((X i).ρ (g i)).trace) D D' :=
  ((Tiny.close (by simpa [Matrix.trace] using tiny_sum fun j => h.tiny far lt j j) (h.mild far).trace
    ((h.near lt).mild far).trace).comp fun i (z : D i) => z.1).within m

theorem inverse (k : Tame Q S g') (far : S.Small fun i => (X i).far) (kind : Bool) :
    Inverse S (fun i => (X i).move kind (g i) (g' i)) fun i => (X i).move kind (g i)⁻¹ (g' i)⁻¹ := by
  have each {g g'} (h : Tame Q S g) (k : Tame Q S g') :
      S.Close (fun i m => act (M := M i) ((X i).ρ (g i)⁻¹) ((X i).ρ (g' i)⁻¹) (act ((X i).ρ (g i)) ((X i).ρ (g' i)) m)) fun _ m => m :=
    (close_act_act (h.mild far) (k.mild far) (h.inv.mild far) (k.inv.mild far)).trans (close_of_eq fun i m => by
      rw [← (X i).map_mul (h.inv.mem i) (h.mem i), ← (X i).map_mul (k.mem i) (k.inv.mem i)]; simp [(X i).map_one])
  have main {g g'} (h : Tame Q S g) (k : Tame Q S g') :
      Inverse S (fun i => (X i).move true (g i) (g' i)) fun i => (X i).move true (g i)⁻¹ (g' i)⁻¹ :=
    ⟨isAlmostHom_act (h.inv.mild far) (k.mild far), isAlmostHom_act (h.inv.inv.mild far) (k.inv.mild far), each h.inv k,
      by simpa only [Setting.move, inv_inv] using each h k.inv⟩
  cases kind
  exacts [main k h, main h k]

theorem maps_figure (k : Tame Q S g') (far : S.Small fun i => (X i).far) (approx : S.IsApprox D) (hx : Tame Q S x)
    (eq : ∀ i, (g i)⁻¹ * x i * g' i = x' i) (kind : Bool) :
    S.Maps (fun i => (X i).move kind (g i) (g' i)) (fun i => figure kind ((X i).ρ (x i)) (D i)) fun i => figure kind ((X i).ρ (x' i)) (D i) := by
  have hx' := ((h.inv.mul hx).mul k).of_eq eq
  cases kind
  · refine maps_hyperplanes approx approx (k.inv.mild far) (h.mild far) (hx.mild far) (hx'.mild far) mild_one maps_scale_one fun i => ?_
    rw [← (X i).map_mul (h.mem i) (hx'.mem i), ← (X i).map_mul ((h.mul hx').mem i) (k.inv.mem i), ← eq]; simp [mul_assoc]
  · refine maps_lines (h.inv.mild far) (k.mild far) (hx.mild far) (hx'.mild far) mild_one maps_scale_one fun i => ?_
    rw [← (X i).map_mul (h.inv.mem i) (hx.mem i), ← (X i).map_mul ((h.inv.mul hx).mem i) (k.mem i), eq, one_smul]

theorem carries_tails (k : Tame Q S g') (far : S.Small fun i => (X i).far) (kind t : Bool) (N : ∀ i, Ideal (R i)) :
    Carries S G.points (fun i => (X i).move kind (g i) (g' i)) (fun i => (X i).move kind (g i)⁻¹ (g' i)⁻¹)
      (fun i => G.points.subgroupPointNoise (tails ι (M i) t (N i))) fun i => G.points.subgroupPointNoise (tails ι (M i) t (N i)) := by
  refine (h.inverse k far kind).carries (represents_subgroupPointNoise _) (represents_subgroupPointNoise _) ?_ ?_ <;> cases kind <;>
    exact maps_of_mem fun _ _ => act_mem_tails _ _

end Tame

theorem tame_pt : Tame Q (S.comap Sigma.fst) fun j : Σ i, (X i).Cell => (X j.1).pt j.2 :=
  ⟨fun j => by simpa using mul_mem (Q.base_mem ((X j.1).cls j.2)) (Q.le ((X j.1).cls_mem j.2)),
    (small_const _ 2).mono fun j => (X j.1).abs_u_le j.2⟩

theorem inv_mul_rep_cells_mul (i : I) (x y : Pt K) (k) : x⁻¹ * ((X i).cells x y).rep k * y = (X i).pt k := by rw [(X i).rep_eq]; group

theorem isSystem_cells (far : S.Small fun i => (X i).far) (le : ∀ i, (y i).u + 3 * (X i).far ≤ (x i).u) :
    IsSystem S X (fun i => (X i).cells (x i) (y i)) x y := by
  have le' i : (y i).u + (X i).far ≤ (x i).u := by linarith [le i, (X i).two_le]
  exact ⟨tame_pt.of_eq fun _ => (inv_mul_rep_cells_mul ..).symm, far.mono fun i => (X i).total (le' i),
    ⟨_, fun i => (X i).fits _ _, by simpa using S.small_const 0, fun i => by linarith [le i, abs_le.1 ((X i).total (le' i))]⟩,
    fun i => ⟨1, one_mem _, 1, one_mem _, _, fun k => by rw [inv_mul_rep_cells_mul, one_mul, mul_one]; exact (X i).cls_mem k, (X i).balanced (le' i)⟩⟩

theorem IsSystem.pos (s : IsSystem S X C x y) (i : I) : 0 < totalSize (C i).depth := let ⟨_, _, _, _, _, _, h⟩ := s.spans i; h.1

theorem IsSystem.small (s : IsSystem S X C x y) : S.Small fun i => (y i).u - (x i).u := by
  obtain ⟨top, -, small, le⟩ := s.fits
  exact (small.add s.total).mono fun i => by have := le i; have := (X i).two_le; grind

theorem IsSystem.move (s : IsSystem S X C x y) (h : Tame Q S g) (k : Tame Q S g') (ex : ∀ i, x' i = x i * g i) (ey : ∀ i, y' i = y i * g' i) :
    IsSystem S X C x' y' := by
  obtain ⟨top, fits, small, le⟩ := s.fits
  refine ⟨(((h.inv.comap _).mul s.tame).mul (k.comap _)).of_eq fun j => by simp [ex, ey, mul_assoc],
    (s.total.add h.small).mono fun i => by simpa [ex, ← sub_sub] using abs_sub _ _,
    ⟨top, fits, (small.add k.small).mono fun i => by simpa [ey, ← sub_sub] using abs_sub _ _, le⟩, fun i => ?_⟩
  obtain ⟨a, ha, b, hb, cls, mem, bal⟩ := s.spans i
  exact ⟨_, mul_mem ha (h.mem i), _, mul_mem (inv_mem (k.mem i)) hb, cls, fun l => by simpa [ex, ey, mul_assoc] using mem l, bal⟩

theorem exists_isSystem (far : S.Small fun i => (X i).far) (le : S.Small fun i => (y i).u - (x i).u) {a b : I → ℝ}
    (ha : S.Small fun i => |a i - (x i).u|) (hb : S.Small fun i => (y i).u - b i) :
    ∃ C : ∀ i, Probe T (X i).Cell, IsSystem S X C x y ∧ (∀ i, (C i).Fits (X i).bad (X i).gauge 1 (b i)) ∧
      ∀ i, a i ≤ log (totalSize (C i).depth) ∧ log (totalSize (C i).depth) ≤ a i + 2 * (X i).far := by
  obtain ⟨c, hc, pos, ge⟩ := (hb.max ((le.add ha).add (far.const_mul 2))).exists_nonneg
  have two i := (X i).two_le
  have lt i : (y i).u - c i + 3 * (X i).far ≤ a i + (X i).far := by have := ge i; grind
  refine ⟨_, (isSystem_cells (x := fun i => ⟨a i + (X i).far, (x i).sheet⟩) (y := fun i => ⟨(y i).u - c i, (y i).sheet⟩) far lt).move
    (tame_central (u := fun i => (x i).u - (a i + (X i).far)) ((ha.add far).mono fun i => by have := two i; grind))
    (tame_central (u := c) (hc.mono fun i => (abs_of_nonneg (pos i)).le)) (fun _ => by ext <;> simp) (fun _ => by ext <;> simp),
    fun i => ((X i).fits _ _).mono_top (by have := ge i; grind), fun i => ?_⟩
  have := abs_le.1 ((X i).total (x := ⟨a i + (X i).far, (x i).sheet⟩) (y := ⟨(y i).u - c i, (y i).sheet⟩) (by dsimp only; linarith [lt i, two i]))
  dsimp only at this
  constructor <;> linarith

theorem IsMarking.isBar {κ} (m : IsMarking S X D kind κ) (x y : I → Pt K) :
    IsBar S X D kind (fun i => (X i).cells (x i) (y i)) x y fun i => (X i).eta kind (κ i) (x i) (y i) :=
  ⟨fun i k => G.points.noise (κ i k), by simp only [inv_mul_rep_cells_mul]; exact IsGauge.represents m, short_of_eq fun _ => rfl⟩

theorem IsBar.isBox (b : IsBar S X D kind C x y Z) (s : IsSystem S X C x y) : IsBox S X D kind x y Z := ⟨_, _, C, s, b⟩

theorem IsMarking.isBox {κ} (m : IsMarking S X D kind κ) (far : S.Small fun i => (X i).far)
    (le : ∀ i, (y i).u + 3 * (X i).far ≤ (x i).u) : IsBox S X D kind x y fun i => (X i).eta kind (κ i) (x i) (y i) :=
  (m.isBar x y).isBox (isSystem_cells far le)

theorem IsBar.near : IsBar S X D kind C x y Z → (S.Short fun i => dist (Z' i) (Z i)) → IsBar S X D kind C x y Z'
  | ⟨z, r, s⟩, k => ⟨z, r, k.dist_trans s⟩

theorem IsBox.near : IsBox S X D kind x y Z → (S.Short fun i => dist (Z' i) (Z i)) → IsBox S X D kind x y Z'
  | ⟨_, _, _, s, b⟩, k => (b.near k).isBox s

theorem IsBox.small : IsBox S X D kind x y Z → S.Small fun i => (y i).u - (x i).u | ⟨_, _, _, s, _⟩ => s.small

theorem IsBar.short : IsBar S X D kind C x y Z → IsBar S X D kind C x y Z' → S.Short fun i => dist (Z i) (Z' i)
  | ⟨z, r, s⟩, ⟨z', r', s'⟩ => by
    obtain ⟨e, short, pos, le⟩ := exists_short_bound ((r.short r').const_mul (Fintype.card (ι × ι)))
    exact s.dist_trans (.dist_trans (short.of_dist_le fun i => dist_bary_le _ (pos i) fun k => (dist_datum ..).trans_le (le i k)) s'.dist_symm)

theorem IsBar.arrow {R' : I → Type} [∀ i, CommRing (R' i)] [∀ i, Finite (R' i)] {M' : I → ℕ} [∀ i, NeZero (M' i)]
    {X' : ∀ i, Setting T G Q (R' i) (M' i)} {D' Z'} (b : IsBar S X D kind C x y Z) (b' : IsBar S X' D' kind C x' y' Z')
    {θ : ∀ i, Reg ι (R i) (M i) → Reg ι (R' i) (M' i)} (hθ : S.IsAlmostHom θ)
    (maps : (S.comap Sigma.fst).Maps (fun j : Σ i, V i => θ j.1)
      (fun j => figure kind ((X j.1).ρ ((x j.1)⁻¹ * (C j.1).rep j.2 * y j.1)) (D j.1))
      fun j => figure kind ((X' j.1).ρ ((x' j.1)⁻¹ * (C j.1).rep j.2 * y' j.1)) (D' j.1)) :
    S.Arrow (P := fun _ => G.points) θ Z Z' := by
  obtain ⟨z, r, s⟩ := b
  obtain ⟨z', r', s'⟩ := b'
  obtain ⟨e, short, pos, le⟩ := exists_short_bound ((r.arrow r' (hθ.comap _) maps).short.const_mul (Fintype.card (ι × ι)))
  refine .near_left (.near_right ?_ s'.dist_symm) s.dist_symm
  exact short.arrow fun i => shearDist_bary_le _ (pos i) fun k => (shearDist_datum ..).trans_le (le i k)

theorem IsBar.carries (b : IsBar S X D kind C x y Z) (b' : IsBar S X D kind C x' y' Z') (a : Admits S X D N) (s : IsSystem S X C x y)
    (h : Tame Q S g) (k : Tame Q S g') (ex : ∀ i, x' i = x i * g i) (ey : ∀ i, y' i = y i * g' i) :
    Carries S G.points (fun i => (X i).move kind (g i) (g' i)) (fun i => (X i).move kind (g i)⁻¹ (g' i)⁻¹) Z Z' := by
  obtain ⟨z, r, n⟩ := b
  obtain ⟨z', r', n'⟩ := b'
  have inv := (h.inverse k a.far kind).comap (Sigma.fst (β := V))
  refine .near (.bary ((inv.carries r r' ?_ ?_).datum inv _ kind) fun i => (C i).apart) n n'
  · exact (h.comap _).maps_figure (X := fun j : Σ i, V i => X j.1) (k.comap _) (a.far.comap _) (a.digits.approx.comap _) s.tame
      (by simp [ex, ey, mul_assoc]) kind
  · exact (h.inv.comap _).maps_figure (X := fun j : Σ i, V i => X j.1) (k.inv.comap _) (a.far.comap _) (a.digits.approx.comap _)
      (s.move h k ex ey).tame (by simp [ex, ey, mul_assoc]) kind

end FontaineMazurTheory.Local.Lattice
