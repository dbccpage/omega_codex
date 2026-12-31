import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.RoundBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.PolytopeSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.ComparableDeepModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.BaseScalarTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.LetterSites
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.PolytopeRegularisation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Far.Halves Set Covers
open Grand.Variety (late emb)
open Summit.Transport (IsAmple cost thinAt)
open Transport.Frame (rowsOf)
open QuaternionForms (move)
open scoped Grand.Volume
variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {θ t K : ℝ} {f : X.F}

variable (X) in
def IsKey (Q Z : P → ℝ) (θ t : ℝ) (f : X.F) : Prop := ∃ x ≥ (0 : ℝ), ∃ σ ∈ X.self.secs (θ • Q + x • Z), ∃ q ∈ X.self.secs (t • Q + (θ • Q + x • Z)),
  1 - θ ≤ ‖σ‖ ∧ ‖X.self.embed f * σ - q‖ ≤ θ

theorem IsKey.copy {Q Z} (g : Laurent.Sym) : IsKey X Q Z θ t f → IsKey X Q Z θ t (g • f)
  | ⟨x, z, _, a, _, b, rank, near⟩ => have eq (s : X.self.Fn) : ‖g • s‖ = ‖s‖ := by simp
    ⟨x, z, _, Summit.Model.Over.smul_mem_sections_of_mem g a, _, Summit.Model.Over.smul_mem_sections_of_mem g b, by rwa [eq], by rwa [map_smul, ← smul_mul', ← smul_sub, eq]⟩

theorem IsKey.one {Q Z} (pos : 0 ≤ Q) (θ0 : 0 ≤ θ) (t0 : 0 ≤ t) : IsKey X Q Z θ t 1 :=
  have z : 0 ≤ θ • Q + (0 : ℝ) • Z := by simpa using smul_nonneg θ0 pos
  ⟨0, le_rfl, 1, ⟨1, X.self.all.one z, map_one X.self.fn⟩, 1, ⟨1, X.self.all.one (add_nonneg (smul_nonneg t0 pos) z), map_one X.self.fn⟩, by simpa, by simpa⟩

theorem IsKey.eventually {Q Z : Deg H} (cQ : Cvx Q) (cZ : Cvx Z) (pos : 0 < θ) : IsKey X Q Z θ t f →
    ∀ᶠ N : ℝ in atTop, ∀ u, Cvx (u - (Q + N • Z)) → ∃ e σ q, Covers.IsRatio (Y := X.self) u θ (t • Q) e (X.self.embed f) σ q := by
  rintro ⟨x, z, _, ⟨σ, a, rfl⟩, _, ⟨q, b, rfl⟩, rank, near⟩
  exact ((tendsto_id.const_mul_atTop pos).eventually_ge_atTop x).mono fun N (l : x ≤ θ * N) u c =>
    ⟨θ • Q + x • Z, σ, q, (cQ.smul pos.le).add (cZ.smul z), ((c.smul pos.le).add (cZ.smul (sub_nonneg.2 l))).congr (b := θ • u - _), a, b, rank, near⟩

variable {n : ℕ} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n} (D : Data X c)

namespace Data

theorem eventually_key {l : ℝ} (long : l ∈ Ioc 1 2) : ∀ᶠ j in atTop, ∀ ⦃Z⦄, Z ∈ D.bases → ∀ (p : Middle.Ratio c.toSetup) ⦃f θ⦄, p.src ≤ p.tgt →
    ‖p.num - .mk late f * p.den‖ ≤ 1 - ‖p.den‖ → 1 - θ / 2 < ‖p.den‖ → (p.e : ℝ) ∈ Ico 0 (θ / 2) →
    ∀ᶠ i in late, IsKey X (D.π (c.Θ.Q D.χ j)) Z θ (l * (p.tgt - p.src)) (D.hosts.hom (f i)) := by
  have l0 := one_pos.trans long.1
  filter_upwards [D.eventually_below, D.shtukas.eventually_atMost_add_smul_div c.Θ (sub_pos.2 long.1)] with j below late Z base p f θ le near rank narrow
  have θ0 : 0 ≤ θ := by linarith only [narrow.1, narrow.2]
  have lo : θ / 2 ≤ θ / l := div_le_div_of_nonneg_left θ0 l0 long.2
  have hi : θ / l ≤ θ := div_le_self θ0 long.1.le
  refine (eventually_fraction D.hosts (θ := θ / l) (Divisors.smul_mem l0.le (D.half.pull (D.hosts.convex j))) base.1.convex (deep base) (fun m a one => ?_) p le near
    (by linarith only [rank, lo]) ⟨narrow.1, narrow.2.trans_le lo⟩).mono fun i ⟨x, z, σ, a, q, b, big, near⟩ => ?_
  · refine (below.2 (U := c.Θ.Q D.χ m ⊔ l • c.Θ.Q D.χ j) (V := l • c.Θ.Q D.χ j) ((late 0 m).mono fun v => ?_) _ (mul_pos (sub_pos.2 one) l0)).trans (.of_le (le_of_eq ?_))
    · change max (c.Θ.Q D.χ m v) (l * c.Θ.Q D.χ j v) - l * c.Θ.Q D.χ j v ≤ max (c.Θ.Q D.χ m v - (c.Θ.Q D.χ j v + (l - 1) * c.Θ.Q D.χ j v)) 0
      exact sub_le_iff_le_add.2 (max_le (by grw [← le_max_left]; linarith only) (le_add_of_nonneg_left le_sup_right))
    rw [map_smul]; module
  simp only [smul_smul, div_mul_cancel₀ _ l0.ne', mul_comm (_ - _ : ℝ) l] at a b
  exact ⟨x, z, _, ⟨σ, a, rfl⟩, _, ⟨q, b, rfl⟩, (sub_le_sub_left hi _).trans big, near.trans hi⟩

theorem exists_pair [NeZero d] (z : 0 < K) : ∀ᶠ k : ℝ in atTop, ∀ ⦃s⦄ ⦃ω : ℝ → ℝ⦄, 0 < s → Tendsto ω (𝓝[>] 0) (𝓝 0) → ∃ ω', Tendsto ω' (𝓝[>] 0) (𝓝 0) ∧
    ∀ {H} {p Q Z : Deg H} {𝒵 𝓣 𝓢 δ} {Y : X.Over} {E : Bool → Y.Cx H} {R} {J L J' L' : Site ↪ Site}, X.IsBig H → IsAmple (X.self.all.rich H) p → Cvx Q → Cvx Z ∧ 0 ≤ Z.1 →
    Cvx (p - (Q + Z)) → (∀ t ∈ 𝓣, t ∈ Icc 0 K ∧ t / k ∈ 𝓢) → Disjoint (range J) (range L) → Disjoint (range J') (range L') →
    (∀ j, Transport.IsFine 𝒵 (k • p) (E j) ∧ Transport.size (k • p) (E j) ≤ s / cost d 1 ∧ ∀ x ∈ Ioc 0 1, thinAt (k • p) x (E j) ≤ ω x) →
    Covers.Alike (k • p) (k • Q) (k • Z) (fun e => nearIn (range D.uncovers.ι) (e • (k • Z).1)) J 𝓢 (Icc 0 1) δ (rowsOf <| E ·) R →
    ∃ (Y' : X.Over) (M : Bool → Y'.Mod H) (R' : _), (∀ j, Covers.IsDeep p K ω' 𝒵 (M j) s ∧ ∀ a, In K p a → Summit.Model.dim (M j) a = (E j).obj.chi a) ∧
      Covers.Alike p Q Z (fun e => nearIn (X := X) (range (emb D.half.B.L (moved D.own X D.half.change).F)) (e • Z.1)) J' 𝓣 (Icc 0 K) δ M R' ∧
      ∀ ⦃f θ⦄, 3 * θ ∈ Ioc 0 1 → ∀ t ∈ 𝓣, ∀ t' ∈ 𝓣, (∀ b ∈ Icc (0 : ℝ) 1,
        Respects (k • p) R (3 * θ) δ ((t / k) • k • Q + b • k • Z) ((t' / k) • k • Q + b • k • Z) (move L (D.hosts.hom f))) →
        ∀ b ∈ Icc 0 K, Respects p R' (2 * θ) δ (t • Q + b • Z) (t' • Q + b • Z) (move L' (D.hosts.hom f)) := by
  filter_upwards [exists_deep_pair X (K := 676 * (26 * K)) (by positivity), eventually_ge_atTop 1, eventually_ge_atTop K] with k pair one large s ω s0 lim
  have c0 := Transport.cost_twist_constant_pos d 1; have k0 := one_pos.trans_le one
  replace lim : Tendsto (cost d 1 * (1 + cost d 1) / s * ω ·) (𝓝[>] 0) (𝓝 0) := by simpa using lim.const_mul _
  refine ⟨_, tendsto_slower (by simpa using lim.const_mul s) s, fun {H p Q Z 𝒵 𝓣 𝓢 δ Y E R J L J' L'} big am cQ base le rows old new fine alike => ?_⟩
  have cZ := base.1
  have wide {a} (h : In K p a) : In (676 * (26 * K)) p a := h.mono (cvx am) (by linarith only [z])
  have inside {t b} (x : t ∈ Icc 0 K) (y : b ∈ Icc 0 K) := wide (a := t • Q + b • Z) ⟨((cvx am).smul z.le).add ((cQ.smul x.1).add (cZ.smul y.1)),
    ((le.smul z.le).add ((cQ.smul (sub_nonneg.2 x.2)).add (cZ.smul (sub_nonneg.2 y.2)))).congr⟩
  have unit {b} (y : b ∈ Icc 0 K) : b / k ∈ Icc 0 1 := ⟨div_nonneg y.1 k0.le, (div_le_one k0).2 (y.2.trans large)⟩
  have eq (t : ℝ) (a : Deg H) : (t / k) • k • a = t • a := by rw [smul_smul, div_mul_cancel₀ _ k0.ne']
  obtain ⟨M, R₁, deep, first, letters⟩ := pair (p := p) (s := s) R big am (fun j => ⟨(fine j).1, by
    grw [(Exact.thinAt_down (Y := Y) (θ := 0) (θ' := 0) (h := p) am.nef one le_rfl (by simp) zero_le_one (E j)).2, (fine j).2.1, mul_div_cancel₀ _ c0.ne'], fun x m => by
    grw [(Exact.thinAt_down (Y := Y) (h := p) am.nef one m.1.le (le_mul_of_one_le_right m.1.le one) m.2 (E j)).1, (fine j).2.2 x m]
    exact le_of_eq (show _ = s * (cost d 1 * (1 + cost d 1) / s * ω x) by field_simp)⟩) lim
  obtain ⟨Y', M', R', deep', second, more⟩ := D.uncovers.exists_alike (Y := Y) (p := p) (Q := Q) (Z := Z) (𝓣 := 𝓣) (𝓑 := Icc 0 K) (ε := δ) big am z (deep · |>.1) old new <|
    first (𝓕 := fun e => nearIn (range D.uncovers.ι) (e • Z.1)) (J := J) (fun t m _ => inside (rows t m).1) ⟨fun t m b y => by rw [← eq t, ← eq b]; exact alike.graph _ (rows t m).2 _ (unit y), fun t m b y b' y' l => by
      rw [← eq t, ← eq b, ← eq b', ← Submodule.coe_smul, ← eq (b' - b), sub_div]; exact alike.base _ (rows t m).2 _ (unit y) _ (unit y') (by gcongr)⟩
  refine ⟨Y', M', R', fun j => ⟨(deep' j).1, fun a m => ((deep' j).2 a).trans ((deep j).2 a (wide m))⟩, D.alike_large (cvx am) cZ base.2 second,
    fun f θ small t m t' m' h b y => more (D.weight f) (letters ⟨small.1.le, small.2⟩ (inside (rows t m).1 y) (inside (rows t' m').1 y) ?_) (by linarith only [small.1])⟩
  rw [← eq t, ← eq t', ← eq b]; exact h _ (unit y)

def unit (i : ℕ) : P → ℝ := D.π fun p => (D.χ p).G (c.Θ.γ 0 - c.Θ.γ i)

theorem flat_unit (i) (t : ℝ) : IsConvex (t • D.unit i) := D.toModel.isPull.convex (.of_unit (Submodule.smul_mem _ t (D.shtukas.units.unit (c.Θ.γ 0 - c.Θ.γ i))))

theorem sub_unit (j i) : D.π (c.Θ.Q D.χ j) - D.unit i = D.π (c.Θ.div D.χ j i) := by rw [c.Θ.div_eq D.χ j i]; ext; simp [unit]; ring

theorem eventually_unit (i) : ∀ᶠ j in atTop, D.unit i ≤ D.π (c.Θ.Q D.χ j) :=
  let ⟨k, m⟩ := mem_iUnion.1 (c.exhausts.ge ⟨(c.γ i).2, c.mem i⟩)
  (eventually_ge_atTop k).mono fun j l p => (map_sub ..).trans_le (Polytopes.le_hull (c.Θ.finite j) (c.terms i ▸ c.Θ.mono l m) _ (D.pr p))

theorem unit_mem (i) (a : ℚ) : D.hosts.fn (c.M.x (a • c.γ i)) ∈ X.self.secs ((a : ℝ) • D.unit i) := by
  obtain ⟨m, φ, eq, val⟩ := D.scalar D.labels.one_mem (c.mem i)
  have := scalar_mem (X := X) (a • φ)
  rw [eq, D.label_one] at this
  exact Summit.Model.Over.IsCleared.sections_le_of_le (fun p => by simp [map_rat_smul, val, unit, c.terms i, Rat.smul_def]) this

end Data
end FormsAsCovers.Summit.Robustness.Whole
