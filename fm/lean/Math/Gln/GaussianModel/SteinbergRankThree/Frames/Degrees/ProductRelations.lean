import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Radius

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Hodge

variable {Ω : Lin} [Tensor Ω] [Complete Ω]

theorem exists_rawHull_relations {k : SubField Ω} {E K L : Ω.Sub Unit} {κ b D θ x : ℝ} (e : k E) (l : K ≤ L) (p : 0 < κ) (z : 0 < D) (lt : D < b)
    (full : κ * (b ^ 2 * exc E K - θ) ≤ rawHull k (κ * b ^ 2) E K) (few : rawHull k (κ * (b + D) ^ 2) E L ≤ κ * (b ^ 2 * exc E L + x - θ)) :
    ∃ C, k C ∧ (∀ R, On R E → On R K → On R L → On R C) ∧ C ≤ E ∧
      (2 * exc C L + exc E K - exc E L - exc C K) * (b * D) ≤ 2 * x ∧ exc C K * (b - (sys C K).rad k κ b) * (2 * b - D) ≤ x := by
  have n (r : ℝ) : 0 ≤ κ * r ^ 2 := by positivity
  have b0 := z.trans lt
  have bD := sub_pos.2 lt
  obtain ⟨M, m, om⟩ : ∃ M, IsMinimiser k (κ * (b + D) ^ 2) E L M ∧ ∀ R, On R E → On R L → On R M := ⟨_, isMinimiser e (n _) L, fun _ => on_minimiser (n _)⟩
  obtain ⟨C, c, oc⟩ : ∃ C, IsMinimiser k (κ * (b - D) ^ 2) M K C ∧ ∀ R, On R M → On R K → On R C :=
    ⟨_, isMinimiser m.mem (n _) K, fun _ => on_minimiser (n _)⟩
  rw [m.eq] at few
  have σ := exc_nonneg M L
  have split (Y) : exc Y K = exc Y L + exc (Y ⊓ L) K := by rw [← excess_inf_eq_add₂, inf_of_le_right l]
  have rank : exc M K ≤ exc E K - exc E L + exc M L := by linarith [split M, split E, excess_mono₃ (inf_le_inf_right L m.le) (le_refl K)]
  have gap := sub_nonneg.2 ((excess_mono₃ c.le (le_refl K)).trans rank)
  have h₁ : exc M L * (2 * b * D + D ^ 2) ≤ x := le_of_mul_le_mul_left (by
    linarith [mul_exc_sub_unnormalisedHull_anti e (n b) l, rawHull_le (N := E) (A := L) (n b) m.mem]) p
  have h₂ : κ * (b ^ 2 * exc C K + (exc E K - exc E L + exc M L - exc C K) * (b * D) - x) ≤ rawHull k (κ * b ^ 2) C K := by
    have : 0 ≤ κ * (exc M L * (2 * b * D + D ^ 2) + (exc E K - exc E L + exc M L - exc C K) * (D * (b - D))) := by positivity
    linarith [rawHull_le_add_excess (k := k) (n b) E M K, rawHull_le_add_excess (k := k) (n b) M C K, c.corank_le, mul_le_mul_of_nonneg_left rank (n (b - D))]
  have h₃ := le_of_mul_le_mul_left (h₂.trans ((unnormalisedHull_le_mul c.mem (n b)).trans_eq (mul_assoc ..))) p
  have pos := mul_nonneg gap (mul_pos b0 z).le
  refine ⟨C, c.mem, fun R a b c => oc R (om R a c) b, c.le.trans m.le, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right (excess_mono₃ c.le (le_refl L)) (mul_pos b0 z).le, show 0 ≤ exc M L * (b * D + D ^ 2) by positivity]
  obtain o | o := (exc_nonneg C K).eq_or_lt
  · nth_rw 1 [← o]; linarith
  have ch := (Sys.over_sys (F := ⊤).2 ⟨c.mem, trivial, o⟩).chord p bD (sub_le_self b z.le)
  rw [Sys.hull_sys, Sys.hull_sys, c.unnormalisedHull_self (n _) le_rfl le_rfl] at ch
  field_simp at ch
  exact le_of_mul_le_mul_left (by linarith [mul_nonneg p.le pos]) p

variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {X : Sys Ω} {T : Frame Ω G P} {d δ ε : ℝ}

theorem eventually_le_hull_pad_mul (x : X.Over v.const v.field) (m : T ∈ v.frames) (e : 0 < ε) :
    ∀ᶠ α : Profile G in thin G, T.width ^ 2 - ε ≤ α.area * (v.pad T α * X).hull v.const (T.width ^ 2 / α.area) := by
  have := Leaves.le_hull (v := v) (ι := Empty) (L := nofun) (α := nofun) (w := T.width) (p := 0) v.tower.small T.width_pos ⟨nofun, nofun, nofun, nofun⟩
    (by simp) (by simp) T.width_pos.le e
  rw [Level.thin_bot] at this
  filter_upwards [this] with α h
  exact le_trans (by simpa using h T m rfl _ (sq_nonneg T.width))
    (mul_le_mul_of_nonneg_left (Sys.hull_le_mul v.rich (v.source_pad m α) x (div_nonneg (sq_nonneg _) α.area_nonneg)) α.area_nonneg)

theorem eventually_tower_fits (m : T ∈ v.frames) : ∀ᶠ α in thin G, v.tower.Fits T α := by simpa using v.tower.thin_fits m

namespace DegLe

theorem hull_le_of_le (x : v.DegLe X d) {T} (m : T ∈ v.frames) {a r ε : ℝ} (p : 0 < a) (l : a ≤ r) (e : 0 < ε) : ∀ᶠ α : Profile G in thin G,
    α.area * (v.pad T α * X).hull v.const (r ^ 2 / α.area) + r / a * (α.area * (v.pad T α * X).hull v.const (a ^ 2 / α.area)) ≤
      (r + a) * (T.width + d) + ε := by
  have s : 0 < r + a := by linarith
  filter_upwards [x.rad_le m (p.trans_le l) (div_pos e s), eventually_tower_fits m] with α h f
  have c := ((f.over.mul x.over).chord (one_div_pos.2 (Divisor.area_pos.2 f.ne_zero)) p l).trans (mul_le_mul_of_nonneg_left h s.le)
  rw [mul_add _ _ (ε / _), mul_div_cancel₀ _ s.ne', one_div_mul_eq_div, one_div_mul_eq_div, div_div_eq_mul_div] at c
  linarith

theorem hull_le (x : v.DegLe X d) {T} (m : T ∈ v.frames) {r ε : ℝ} (l : T.width ≤ r) (e : 0 < ε) : ∀ᶠ α : Profile G in thin G,
    α.area * (v.pad T α * X).hull v.const (r ^ 2 / α.area) ≤ T.width ^ 2 + (r + T.width) * d + ε := by
  have w := T.width_pos
  obtain ⟨θ, p, s⟩ := exists_pos_mul_lt (half_pos e) (r / T.width)
  filter_upwards [x.hull_le_of_le m w l (half_pos e), eventually_le_hull_pad_mul x.over m p] with α h f
  linarith [mul_le_mul_of_nonneg_left f (div_nonneg (w.le.trans l) w.le), show r / T.width * T.width ^ 2 = r * T.width by field_simp]

theorem wide (x : v.DegLe X d) (p : 0 < δ) {D : ℝ} (z : 0 < D) : ∃ W, ∀ T ∈ v.frames, W ≤ T.width → ∀ᶠ α : Profile G in thin G,
    α.area * (v.pad T α * X).hull v.const ((T.width + D) ^ 2 / α.area) ≤ T.width ^ 2 + 2 * T.width * (d + δ) :=
  ⟨D * d / δ, fun T m l => (x.hull_le m (le_add_of_nonneg_right z.le) (mul_pos T.width_pos p)).mono fun α h => by linarith [(div_le_iff₀ p).1 l]⟩

end DegLe

omit [IsRich Ω] in
theorem pad_mul_sys_off {N A : Ω.Sub Unit} (n : On T.sitesᶜ N) (a : On T.sitesᶜ A) (α) :
    v.pad T α * sys N A = sys (T.space ⊓ N) (T.K v.pt α ⊔ A) := sys_mul T.on_space (T.on_K ..) n a

theorem relations_of_wide (x : X.Over v.const v.field) (d : ℝ) (p : 0 < δ) : ∃ D > 0, ∃ W, ∀ T ∈ v.frames, W ≤ T.width → ∀ N A, On T.sitesᶜ N →
    On T.sitesᶜ A → sys N A = X → ∀ᶠ α : Profile G in thin G,
      α.area * (v.pad T α * X).hull v.const ((T.width + D) ^ 2 / α.area) ≤ T.width ^ 2 + 2 * T.width * (d + δ / 4) →
      ∃ C, v.const C ∧ (∀ R, On R N → On R A → On (T.sites ∪ R) C) ∧ C ≤ T.space ⊓ N ∧
        2 * exc C (T.K v.pt α ⊔ A) + T.unit * α.area * (rk N - exc N A) - exc C (T.K v.pt α) ≤ δ * (T.unit * α.area) ∧
        exc C (T.K v.pt α) * (T.width - v.rad α T.width (sys C (T.K v.pt α))) ≤ (d * exc N A + δ) * (T.unit * α.area) := by
  obtain ⟨D, z, big⟩ := exists_pos_lt_mul p (4 * d * X.rank + 2 * δ)
  refine ⟨D, z, max (D + 1) ((d * X.rank + δ) * D / δ), ?_⟩
  rintro T m w N A n a rfl
  rw [max_le_iff, div_le_iff₀ p] at w
  rw [Sys.rank_sys] at big w
  have ⟨kn, _, q⟩ := Sys.over_sys.1 x
  have n0 := q.trans_le (excess_le_rk₂ N A)
  have n1 : rk N ≤ 1 := by simpa using (sys N A).size_le_one
  have b := T.width_pos
  filter_upwards [eventually_le_hull_pad_mul (X := sys N ⊥) (Sys.over_const kn (by simpa using n0.ne')) m (half_pos (mul_pos b p)),
    eventually_tower_fits m] with α full f few
  have ar := Divisor.area_pos.2 f.ne_zero
  have u := mul_pos T.unit_pos ar
  have r {B} (o : On T.sitesᶜ B) : exc (T.space ⊓ N) (T.K v.pt α ⊔ B) = T.unit * α.area * exc N B := by
    rw [excess_inf_sup_of_on_compl₂ T.on_space (T.on_K ..) n o, S.exc_K f.fits]
  have r₀ := r (Class.bot _)
  have r₁ := r a
  rw [pad_mul_sys_off n (Class.bot _), Sys.hull_sys, r₀] at full
  rw [pad_mul_sys_off n a, Sys.hull_sys, r₁] at few
  rw [sup_bot_eq, excess_bot₂] at full r₀
  generalize T.unit * α.area = U at *
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos u n0)] at full
  rw [← mul_div_assoc, div_le_iff₀ (mul_pos u q)] at few
  have s : 0 ≤ T.width * δ * U := by positivity
  obtain ⟨C, c, o, l, near, wide⟩ := exists_rawHull_relations (k := v.const) (E := T.space ⊓ N) (K := T.K v.pt α) (L := T.K v.pt α ⊔ A) (b := T.width)
    (θ := T.width * δ * U / 2) (x := T.width * (2 * d * exc N A + δ) * U) (Class.inf _ (v.const_space m) kn) le_sup_left (one_div_pos.2 ar) z
    (by linarith) (by
      simp only [one_div_mul_eq_div, div_le_iff₀ ar, r₀]
      linarith [mul_le_mul_of_nonneg_left n1 s]) (by
      simp only [one_div_mul_eq_div, le_div_iff₀ ar, r₁]
      linarith [mul_le_mul_of_nonneg_left ((excess_le_rk₂ N A).trans n1) s])
  rw [r₀, r₁] at near
  exact ⟨C, c, fun R n a => o _ (Class.inf _ (On.inl T.on_space) (On.inr n)) (On.inl (T.on_K ..)) (Class.sup _ (On.inl (T.on_K ..)) (On.inr a)), l,
    le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left big.le (mul_pos b u).le]) (mul_pos b z),
    le_of_mul_le_mul_right (wide.trans (by linarith [mul_le_mul_of_nonneg_left w.2 u.le])) (by linarith)⟩

end SteinbergRankThree.Surface.Var
