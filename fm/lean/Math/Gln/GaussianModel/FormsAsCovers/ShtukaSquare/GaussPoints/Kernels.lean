import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Pencils

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand GaussianFoundations.Galois Maass Finset 𝔸 Far
open GaussianFoundations hiding Spot red
open GaussianFoundations.Motives (Qbar)
open FormsAsCovers.Blur.Contact (red)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι σ : Type} [Finite ι] [Fintype σ] [DecidableEq σ] {p : Nat.Primes} {𝕜 : Residue (matrices L) p} {δ N ε q : ℝ}

theorem isEquation_self [NeZero n] {β : Set (GL (Fin n) 𝔸)} {X : (Sht (matrices L) n).Sub ι} (h : ∀ l ∈ β, dist (Sht.act _ l X) X ≤ ε) (θ) :
    IsEquation (Contact.modulus θ X + ε) β θ X X := fun E _ y x l m _ _ c => (excess_le_dist₂ ..).trans <|
  (dist_triangle_left ..).trans (add_le_add (c.dist_le θ X) ((Spec.dist_le ..).trans ((y.dist_eq ..).trans_le (h l m))))

variable (Y : Cycle n 𝕜 σ) (v : Spot (matrices L) p) (w : Pos) (l : Cond n)

omit [DecidableEq σ] in
theorem Cycle.exists_member (x d : σ → Qbar) : ∃ G, (line (matrices L)).Member (levels (matrices L)).sites
    ((p : ℕ) ^ v.level * Y.scale * ∑ t ∈ vectors Y.g l.1, max (l.1 (address Y.g t)) 0) (2 * #(vectors Y.g l.1) / ((p : ℕ) ^ v.level * Y.scale * (w * density Y.g)))
    (fun c => Y.model v (x + c • d) w l) G := by
  have := p.2.pos; have := Y.pos; have := w.2; have := density_pos Y.g
  have z : 0 < (p : ℕ) ^ v.level * Y.scale * (w * density Y.g) := by positivity
  have sc := (levels (matrices L)).scale_width z
  obtain ⟨G, m, -⟩ := Gauss.exists_member ((levels (matrices L)).frame _) (z.trans_eq sc.symm) (l.2 / w) (vectors Y.g l.1) (Y.point x).site
    (FarPoint.site ⟨Y.g, ∑ j, d j • Y.dir j⟩) fun t => l.1 (address Y.g t) / (w * density Y.g)
  have site (c : Qbar) : (Y.point (x + c • d)).site = fun t => (Y.point x).site t + c * FarPoint.site ⟨Y.g, ∑ j, d j • Y.dir j⟩ t := by
    ext; simp [FarPoint.site, point, chart, add_mul, mul_add, sum_add_distrib, mul_sum, add_assoc, mul_assoc, mul_left_comm]
  simp only [model, modelAt_eq _ Y.pos, FarPoint.frame, site]
  refine ⟨G, m.mono ((levels _).sites_frame _).le (le_of_eq ?_) (by rw [sc])⟩
  rw [sc, mul_assoc, mul_sum _ _ (w * density Y.g)]; congr 2; ext
  rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, mul_div_cancel₀ _ (by positivity)]

theorem Cycle.ruled (Λ : Lifts p σ δ) (e : Root p) {X : L.Sub Unit} {T} (o : On T X) (c : T.Countable) (apart : Disjoint (levels (matrices L)).sites T)
    (rank : ∀ x, corank₃ (Y.model v x w l) = q) (q0 : 0 < q) {D : ℝ} (D0 : 0 < D) (N0 : 0 < N) (degree : ∑ t ∈ vectors Y.g l.1, max (l.1 (address Y.g t)) 0 ≤ q * D)
    (many : D * (2 * #(vectors Y.g l.1) / (w * density Y.g) / q) ≤ δ ^ 2 * N) :
    Λ.Ruled (matrices L) e ((1 - rk X) * q) (D * Y.scale * (p : ℕ) ^ v.level) N fun x => Y.model v x w l ⊔ X.pow Unit := fun x i J d => by
  have := p.2.pos; have := Y.pos; have := w.2; have := density_pos Y.g
  have z : 0 ≤ 1 - rk X := by simpa using rk_le_card X
  obtain ⟨G, m⟩ := Y.exists_member v w l (e.point (Λ.lift x i) (J.piecewise (Λ.u i) 0)) d
  refine .of_member (h := 2 * #(vectors Y.g l.1) / ((p : ℕ) ^ v.level * Y.scale * (w * density Y.g)) / q)
    ((member_sup m o apart).mono le_rfl (by grw [degree]; exact le_of_eq (by ring)) (le_of_eq (by field_simp))) ((levels _).finite.countable.union c) ?_ (by positivity) N0
    (le_of_eq_of_le (by field_simp) many)
  rw [corank_sup_pow (by sites [m.on_value 0]), rank]

end FormsAsCovers.Blur.Gauss
