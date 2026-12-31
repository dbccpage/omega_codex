import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Induction
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.JetStability

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Tails Filter Topology Submod

variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {F X : ℕ → Sys (Fun K.k)} {C c d h r v μ ν δ ε η θ Λ : ℝ} {R : Set Site} {𝒲 : Ultrafilter (MovingFatPoint₂ O B u)}
  {M : Submod O B u} {Y : O.Ω.Sub Unit}

variable (O) in
def lift (s : ℝ) : SitedFieldEmbedding O.Ω (Fun K.k) := O.emb.comp (O.G.act (.of s s))

theorem lift_mem (s) (Y : O.Ω.Sub Unit) : K.S.V.field (lift O s Y) ∧ (O.G.const Y → K.S.V.const (lift O s Y)) := by
  obtain ⟨e, h⟩ := O.change
  have := And.intro (e.field ⟨O.G.act (.of s s) Y, trivial, rfl⟩) fun c : O.G.const Y => e.const ⟨_, O.G.const_act (.of s s) c, rfl⟩
  rwa [h] at this

theorem excess_top_pos {Ω : Lin} [Tensor Ω] {Y : Ω.Sub Unit} (h : Y ≠ ⊤) : 0 < exc ⊤ Y := (exc_nonneg ..).lt_of_ne' fun e => h (top_unique (excess_eq_zero₂.1 e))

theorem plain_lift (top : Tendsto u (hyperfilter ℕ) atTop) (r0 : 0 < r) (f : O.G.Formula Y) (ne : Y ≠ ⊤) : Plain u fun n => sys ⊤ (lift O (r * u n) Y) := by
  have pos : 0 < exc ⊤ Y := excess_top_pos ne
  have rank (s) : exc ⊤ (lift O s Y) = exc ⊤ Y := by simp [exc]
  have o : (K.scaled u).Over fun n => sys ⊤ (lift O (r * u n) Y) := .of_forall fun n => Sys.over_sys.2 ⟨Class.top _, (lift_mem ..).1, by rwa [rank]⟩
  refine .plain_of_isBoundedRankRational ⟨(o.rational (a := fun i => r * ht ((O.G.height i).emb Y) / exc ⊤ Y) fun i Λ => o.tilt_le Λ.cast_nonneg ?_).1, (exc ⊤ Y)⁻¹, 
    .of_forall fun n => by rw [Sys.rank_sys, rank, inv_mul_cancel₀ pos.ne']; exact Sys.size_le_one _⟩
  filter_upwards [eventually_unit (K := K) top] with n ⟨e, p⟩
  have h := height_formula O (O.G.formula_act (.of (r * u n) (r * u n)) f) i
  rw [O.G.height_act f, Member.scale_diag (by positivity)] at h
  have := (eq_excess_mul_tilt_for_cost (K.S.V.height i) (Λ := Λ * u n) (by positivity) (Class.top _) (lift_mem (r * u n) Y).1 le_top).ge.trans ((tiltHt_le_ht (by positivity) h.1).trans h.2.le)
  rw [rank] at this
  rw [e, div_mul_eq_mul_div, le_div_iff₀' pos]
  exact this.trans_eq (by ring)

variable (𝒲 M) in
def HasMass (μ : ℝ) : Prop := Tendsto (fun y : _ × ℕ => letI p := MovingFatPoint₂.pt y.1 y.2; exc p.part (p.value ⊤ ⊥ ⊔ M.Z y.1 y.2) / p.mass)
  ((𝒲 : Filter (MovingFatPoint₂ O B u)).curry (hyperfilter ℕ)) (𝓝 μ)

instance : ((𝒲 : Filter (MovingFatPoint₂ O B u)).curry (hyperfilter ℕ : Filter ℕ)).NeBot := (𝒲.bind fun T => (hyperfilter ℕ).map (T, ·)).neBot

theorem exists_hasMass (l : ∀ᶠ T in 𝒲, Light T (M.Z T) v) : ∃ μ ∈ Set.Icc 0 v, HasMass 𝒲 M μ :=
  isCompact_Icc.ultrafilter_le_nhds' ((𝒲.bind fun T => (hyperfilter ℕ).map (T, ·)).map _) <| l.mono fun T l => l.mono fun n l =>
    ⟨div_nonneg (exc_nonneg ..) (T.pt n).mass_pos.le, (div_le_iff₀ (T.pt n).mass_pos).2 l⟩

theorem heavy (h : ¬∀ᶠ T in 𝒲, Light T (M.Z T) v) : ∀ᶠ y in (𝒲 : Filter (MovingFatPoint₂ O B u)).curry (hyperfilter ℕ), letI p := y.1.pt y.2
    v * p.mass ≤ exc p.part (p.value ⊤ ⊥ ⊔ M.Z y.1 y.2) := by
  simp only [Light, ← Ultrafilter.eventually_not] at h
  exact eventually_curry_iff.2 (h.mono fun _ h => h.mono fun _ => le_of_not_ge)

open Classical in
def Submod.diagonal (M : Submod O B u) (pos : 0 < μ) : Diagonal O B u :=
  ⟨M.S, fun T n => if (T.pt n).Holds (M.S n) (M.Z T n) then M.Z T n else ⊥, M.countable,
    fun _ n => by split_ifs; exacts [‹_›, ⟨M.countable n, Class.bot _, Class.bot _, bot_le⟩], μ, pos⟩

theorem Submod.diagonal_pt (pos : 0 < μ) {T : MovingFatPoint₂ O B u} {n} (z : (T.pt n).Holds (M.S n) (M.Z T n)) : (M.diagonal pos).pt T n = z.divide pos := by
  simp only [Diagonal.pt, diagonal, ite_eq_left z]

theorem excess_value_sup_inf_le {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {p : Pt k F} {N A Z Z' S S'} (x : (sys N A).Over k F) (z : p.Holds S Z) (z' : p.Holds S' Z')
    (s : p.Preserves ε S Z (sys N A)) (n : On (p.sites ∪ S ∪ S')ᶜ N) (a : On (p.sites ∪ S ∪ S')ᶜ A) :
    exc (p.value N A ⊔ Z ⊓ N) (p.value N A ⊔ Z' ⊓ N) ≤ ε * (p.mass * exc N A) + exc N A * exc (p.value ⊤ ⊥ ⊔ Z) (p.value ⊤ ⊥ ⊔ Z') := by
  have ⟨u, v, _⟩ := Sys.over_sys.1 x
  have := z.on; have := z'.on
  obtain ⟨b, t, _⟩ := p.exists_basis u v ((p.countable.union z.1).union z'.1)
  refine (excess_triangle₄ _ (p.value N A ⊔ Z ⊓ b) _).trans (add_le_add ?_ ((excess_sup_le₂ ..).trans ?_))
  · exact (excess_mono₃ (by order) le_rfl).trans ((excess_sup_self₅ _ (Z ⊓ N)).trans_le (s rfl t (by sites) (by sites) (by sites)))
  rw [excess_eq_zero₂.2 le_sup_left, zero_add, ← t.rk]
  refine excess_tensor_le (by apart) (by apart) (by order) ?_
  rw [Indep.sup_inf (by apart) (by apart)]; exact sup_le_sup (p.value_one_le u v t.le) (inf_le_inf_left _ t.le)

def Diagonal.IsLow (D : Diagonal O B u) (𝒲 : Filter (MovingFatPoint₂ O B u)) (F : ℕ → Sys (Fun K.k)) (r Λ C e : ℝ) : Prop := ∀ {Q} {m : ℕ}, (K.scaled u).Line Q →
  (∀ i, (K.scaled u).deg Q i ≤ width O B) → 0 < m → m ≤ r → ∀ᶠ y in 𝒲.curry (hyperfilter ℕ), ∀ i,
    (K.S.V.height i).tilt (D.jets y.1 y.2 ((Q * F ^ m) y.2)) (Λ * r * (K.scaled u).unit y.2) ≤ (C * m + e * r) * (K.scaled u).unit y.2

namespace HasMass
variable (m : HasMass 𝒲 M μ) (w : ↑𝒲 ≤ fatPointFilter O B u) (pos : 0 < μ)
include m w

theorem gen (x : Plain u X) (e : 0 < ε) : ∀ᶠ y in (𝒲 : Filter (MovingFatPoint₂ O B u)).curry (hyperfilter ℕ), ((M.diagonal pos).pt y.1 y.2).Gen ε (X y.2) := by
  replace e := exists_split e (4 / μ); obtain ⟨ε, rfl, e⟩ := e
  filter_upwards [curry_le w <| (terms_fst M.holds).and <| (x.gen e).and <| (Plain.one.gen e).and (M.preserves x e),
    eventually_abs_le m (fun _ => Pt.mass_pos _) e] with y ⟨z, a, b, c⟩ d
  rw [diagonal_pt pos (z _), div_mul_eq_mul_div]
  exact a.divide b (z _) c pos d

theorem isGood {s} (i : Imposes M s) : (M.diagonal pos).IsGood 𝒲 := by
  refine ⟨w, fun x => m.gen w pos (.line x), fun x e => ?_⟩
  replace e := exists_split e (2 / μ); obtain ⟨ε, rfl, e⟩ := e
  filter_upwards [w (i.later x e), w (fatPointFilter_line x), w M.holds] with T a s z
  filter_upwards [a, eventually_value_vanishes_of_serves (.line x) s.toServes e, terms_fst M.holds, terms_off fun n => (T.pt n).countable.union (M.countable n)] with ⟨T', n⟩ a b z' _
  simp only [diagonal_pt pos (z _), diagonal_pt pos (z' _), Pt.Holds.divide_sites, Pt.Holds.divide_part, Pt.Holds.divide_value, Pt.Holds.divide_mass] at *
  intro N A eq _ _
  have := (z n).on
  specialize a eq (by clear a b; sites) (by clear a b; sites)
  specialize b eq (by clear b; sites) (by clear b; sites)
  rw [Indep.sup_inf (by apart) (by apart)]
  exact (excess_sup_le₂ ..).trans ((add_le_add ((excess_mono₃ le_rfl le_sup_left).trans b) a).trans_eq (by field_simp; ring))

theorem isLow (f : (K.scaled u).Line F) (light : ∀ᶠ T in 𝒲, Light T (M.Z T) v) (approx : Approx M 𝒲 v (4 * (η ^ 2 * r * v))) (root : √r ≤ η ^ 2 * r * v) (grows : Grows O B u F (width O B) C)
    (C0 : 0 < C) (c0 : 0 < c) (v0 : 0 < v) (lo : c * v ≤ μ) (η0 : 0 < η) (η1 : η ≤ 1) (l : 0 ≤ Λ) :
    (M.diagonal pos).IsLow 𝒲 F r Λ (4 * C / c) (2 * (4 + C + 3 * Λ) / c * η) := by
  intro Q x q deg x0 xr
  have r0 : 0 < r := xr.trans_lt' (Nat.cast_pos.2 x0)
  obtain ⟨N, -, near⟩ := approx η ⟨η0, η1⟩ (fun _ => ∅) (by simp) (by simp)
  have plain : Plain u (Q * F ^ x) := .line (q.mul (f.pow x))
  have e := mul_pos η0 v0
  refine eventually_curry_iff.2 ?_
  filter_upwards [near, light, w (grows N q deg .one (by simp)), w M.holds, w N.holds,
    eventually_curry_iff.1 ((m.gen w pos plain one_half_pos).and (curry_le w ((M.preserves plain e).and (N.preserves plain e))))] with T ⟨low, close⟩ light grows z z' all
  have light' : Light T (N.Z T) (2 * v) := by
    filter_upwards [light, close] with n a b
    linarith [excess_triangle₄ (T.pt n).part ((T.pt n).value ⊤ ⊥ ⊔ M.Z T n) ((T.pt n).value ⊤ ⊥ ⊔ N.Z T n), (excess_le_dist₂ ..).trans b,
      mul_le_mul_of_nonneg_right η1 (mul_pos v0 (T.pt n).mass_pos).le]
  filter_upwards [all, close, eventually_all.2 fun i => (grows x0 light' low).eventually N.countable i (mul_nonneg l r0.le)] with n ⟨g, s, s'⟩ close high i
  obtain ⟨P, A, S, -, _, _, _, eq⟩ := ((Q * F ^ x) n).exists_off (((T.pt n).countable.union (M.countable n)).union (N.countable n))
  have gives := (M.diagonal pos).gives T n
  rw [diagonal_pt pos (z n)] at g gives
  rw [← eq] at g s s' ⊢
  have : ((z n).divide pos).sites ⊆ (T.pt n).sites ∪ M.S n := subset_rfl
  have price := (K.scaled u).mul_unit_nonneg_for_price (mul_nonneg l r0.le) n
  have := g.source; have := g.kernel; have := g.pos; have := (z n).mem; have := (z' n).mem; have := (T.pt n).mass_pos; have := (K.scaled u).unit_pos n
  have main := (eq_excess_mul_tilt_for_cost (K.S.V.height i) price (Class.inf _ (Pt.part_mem _) g.source) (Pt.value_mem _ g.source g.kernel) ((T.tight n).divide (z n) pos g.source A)).ge.trans
    (cost_tiltedHeight_le_add_mul_dist _ price (Y := (T.pt n).value P A ⊔ N.Z T n ⊓ P) (Pt.value_mem _ g.source g.kernel) (by member T.pt n))
  have move : dist (((z n).divide pos).value P A) ((T.pt n).value P A ⊔ N.Z T n ⊓ P) ≤ 3 * η * v * ((T.pt n).mass * exc P A) := by
    rw [dist_eq_excess_add_excess] at close ⊢
    rw [(z n).divide_value]
    linear_combination excess_value_sup_inf_le g.1 (z n) (z' n) s (by sites) (by sites) + excess_value_sup_inf_le g.1 (z' n) (z n) s' (by sites) (by sites) + exc P A * close
  have rank : c * v / 2 * ((T.pt n).mass * exc P A) ≤ exc (((z n).divide pos).part ⊓ P) (((z n).divide pos).value P A) := by
    have b := (g.bounds g.source le_rfl).2
    rw [(z n).divide_mass] at b
    linear_combination b + (T.pt n).mass * exc P A / 2 * lo
  rw [← gives g.source g.kernel (by rw [(z n).divide_sites]; sites) (by rw [(z n).divide_sites]; sites)] at main
  have := (K.S.V.height i).tilt_nonneg ((M.diagonal pos).jets T n (sys P A)) price
  grw [← rank, move, high i (by simpa using eq) (by sites) (by sites), (Real.sqrt_le_sqrt xr).trans (root.trans (show _ ≤ η * r * v by gcongr; nlinarith))] at main
  exact le_of_mul_le_mul_left (main.trans_eq (by field_simp; ring)) (by positivity)

theorem steady (top : Tendsto u (hyperfilter ℕ) atTop) (r0 : 0 < r) (le : μ ≤ v) (δ0 : 0 < δ) (δ1 : δ ≤ 1) {a} (e : KernelQuotientStep O u (a * .of r r))
    (off : ∀ n, Disjoint (M.S n) ((e.d n).T ∪ (e.d n).c.new)) (h : ¬∀ᶠ T in 𝒲, Light T ((M.sup (e.part B)).Z T) ((1 - δ) * v)) :
    ∀ᶠ y in (𝒲 : Filter (MovingFatPoint₂ O B u)).curry (hyperfilter ℕ), Steady ((M.diagonal pos).pt y.1 y.2) δ (lift O (r * u y.2) (O.G.member a)) := by
  have p : 0 < δ / 6 := by positivity
  filter_upwards [heavy h, m.gen w pos e.plain p, m.gen w pos .one p, curry_le w <| (terms_fst M.holds).and <| (terms_snd (eventually_unit (K := K) top)).and <|
    terms_off fun n => (e.d n).countable_sites] with ⟨T, n⟩ h g one ⟨z, ⟨_, u0⟩, o⟩
  rw [diagonal_pt pos (z n)] at g one ⊢
  dsimp only [Factor.sites] at *
  obtain ⟨σ, eq⟩ := e.exists_copy n
  have := (z n).on; have := (e.d n).on_A; have := off n; have := (T.pt n).mass_pos
  have k := (e.half n).drift_le ((T.tight n).divide _ _) g one (by rw [(z n).divide_sites]; sites)
  rw [sup_Z, e.part_Z, ← sup_assoc, (e.half n).excess_sup_ideal_eq_two_mul (T.tight n) o (by apart)] at h
  have s := steady_of_le (p := (z n).divide pos) (δ := δ) (e.d n).mem_A (by rw [(z n).divide_sites]; sites) <| by
    simp only [(z n).divide_mass, (z n).divide_part, (z n).divide_value, inf_top_eq] at k ⊢
    have := sub_nonneg.2 δ1
    grw [excess_mono₃ le_rfl (show (T.pt n).value ⊤ (e.d n).A ⊔ M.Z T n ⊔ (e.d n).A ≤ _ by order), ← le] at h
    linarith
  have mul : Member.of r r * .of (u n) (u n) = .of (r * u n) (r * u n) := by ext : 1 <;> simp [funext_iff, Leg.real_mul r0 u0, r0, u0]
  simpa [← eq, lift, mul_assoc, mul] using s.copy σ⁻¹

theorem isPure (top : Tendsto u (hyperfilter ℕ) atTop) (r0 : 0 < r) (f : O.G.Formula Y) (ne : Y ≠ ⊤) (cR : R.Countable) (oY : On R Y) (off : ∀ n, Disjoint (M.S n) R)
    (g : Move M.S fun _ => R) (ν0 : 0 < ν) (c0 : 0 < c) {t : ℕ} (t0 : 0 < t) (small : (3 * t * c + 3 / t) * μ ≤ θ * ν)
    (h : ∀ᶠ y in (𝒲 : Filter (MovingFatPoint₂ O B u)).curry (hyperfilter ℕ), Steady ((M.diagonal pos).pt y.1 y.2) (c * exc ⊤ Y) (lift O (r * u y.2) Y)) :
    ((M.sup (M.copy g)).diagonal ν0).IsPure 𝒲 R (fun n => lift O (r * u n) Y) c θ := fun x => by
  have ρ : 0 < exc ⊤ Y := excess_top_pos ne
  have e : 0 < c * exc ⊤ Y / 5 := by positivity
  have y := plain_lift top r0 f ne
  filter_upwards [h, m.gen w pos (.line x) e, m.gen w pos y e, m.gen w pos ((Plain.line x).mul y) e, m.gen w pos (.line x) one_pos, curry_le w <|
    (terms_fst (M.holds.and (M.sup (M.copy g)).holds)).and <| terms_off fun n => ((M.sup (M.copy g)).countable n).union cR] with ⟨T, n⟩ h g₁ g₂ g₃ g₄ ⟨⟨z, z'⟩, o⟩
  rw [diagonal_pt pos (z n)] at h g₁ g₂ g₃ g₄
  simp only [diagonal_pt ν0 (z' n), Pt.Holds.divide_sites, Pt.Holds.divide_part, Pt.Holds.divide_value, Pt.Holds.divide_mass, sup_S, sup_Z, copy_S, copy_Z, Pi.mul_apply] at *
  intro N A C eq _ _ oC kC le share
  have rank : exc ⊤ Y = exc ⊤ (lift O (r * u n) Y) := by simp [exc]
  replace oY := (lift O (r * u n)).on oY
  rw [← eq] at g₁ g₃ g₄; rw [rank] at ρ h g₁ g₂ g₃
  generalize lift O (r * u n) Y = V at *
  have := off n; have := g.off n; have := (z n).on; have := g₁.pos; have := (T.pt n).mass_pos
  have sites := (z n).divide_sites pos
  have := ((z n).divide pos).mass_pos
  refine (excess_le_of_two_copies (t := t) (α := 3 * c * (μ * ((T.pt n).mass * exc N A * exc ⊤ V))) (θ := 3 / t * (μ * ((T.pt n).mass * exc N A * exc ⊤ V))) (z n) (g.fix n)
    (by sites) (by sites) kC le (by sites) (by sites) (by sites) oC (fun D kD l o e => ?_) ?_).trans (by linear_combination (T.pt n).mass * exc N A * exc ⊤ V * small)
  · refine (excess_le_add_drift ((T.tight n).divide _ _) g₁ g₂ g₃ kD l cR (by rw [sites]; sites) (by rw [sites]; sites) (by rw [sites]; sites) oY o).trans ?_
    grw [e, share, h.le (by rw [sites]; sites), (z n).divide_mass]
    linarith
  have b := (g₄.bounds g₄.source le_rfl (by rw [sites]; sites) (by rw [sites]; sites) (by rw [sites]; sites)).1
  simp only [Pt.Holds.divide_part, Pt.Holds.divide_value, Pt.Holds.divide_mass] at b
  rw [← inf_top_eq ((T.pt n).part ⊓ N), Cut.excess_inf_sup_of_indep (by apart)]
  grw [b]; field_simp; norm_num

end HasMass

theorem exists_diagonal (O : Origin K) (mass : Mass.HasColength O.G) (top : Tendsto u (hyperfilter ℕ) atTop) {f : Fin 2 → _}
    (box : ∀ k, (K.scaled u).Box (f k) (Pi.single k 1)) : ∃ (B : _) (𝒲 : Ultrafilter (MovingFatPoint₂ O B u)), ∃ C > 0, ∀ θ > 0, ∃ c > 0,
    ∀ (𝒜 : Finset (O.Ω.Sub Unit)) (R : Set Site), R.Countable → (∀ Y ∈ 𝒜, O.G.Formula Y ∧ Y ≠ ⊤ ∧ On R Y) → ∀ Λ ≥ 0, ∀ e > 0, ∃ᶠ r in atTop, ∃ D : Diagonal O B u,
      D.IsGood 𝒲 ∧ (∀ n, Disjoint (D.S n) R) ∧ D.IsLow 𝒲 (f 0 * f 1) r Λ C e ∧ ∀ Y ∈ 𝒜, D.IsPure 𝒲 R (fun n => lift O (r * u n) Y) c θ := by
  classical
  obtain ⟨B, grows, small⟩ := ((eventually_grows O).and O.eventually_small).exists
  obtain ⟨C, C0, grows⟩ := grows u f top box _ (@width_pos _ O B).le
  have := fatPointFilter_neBot small top
  obtain ⟨𝒲, w⟩ := Ultrafilter.exists_le (fatPointFilter O B u)
  have unit : (K.scaled u).Box (f 0 * f 1) 1 := by convert (box 0).mul (box 1); simp [funext_iff]
  obtain ⟨c, ⟨c0, -⟩, stop⟩ := exists_stop mass small top w unit C0 fun M _ _ _ q d => grows M q fun i => (d i).trans width_pos.le
  refine ⟨B, 𝒲, 4 * C / c, by positivity, fun θ θ0 => ?_⟩
  obtain ⟨t, large⟩ := exists_nat_gt (6 / (θ * c))
  have t0 : (0 : ℝ) < t := large.trans' (by positivity)
  refine ⟨1 / t ^ 2, by positivity, fun 𝒜 R cR h Λ l e e0 => frequently_atTop.2 fun r₀ => ?_⟩
  choose! L 𝓜 𝒳 formula control using fun Y m => controlled (h Y m).1
  have tiny (a) {b : ℝ} (p : 0 < b) : ∀ᶠ δ in 𝓝[>] 0, a * δ ≤ b := ((tendsto_id.const_mul a).eventually_le_const (by simpa)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, ⟨δ0, δ1⟩, δe, δL⟩ := (Eventually.and (Ioc_mem_nhdsGT one_half_pos) <| (tiny (2 * (4 + C + 3 * Λ) / c) e0).and <| (eventually_all_finset 𝒜).2 fun Y m =>
    tiny (L Y) (b := 1 / t ^ 2 * exc ⊤ Y) (mul_pos (by positivity) (excess_top_pos (h Y m).2.1))).exists
  obtain ⟨r, far, v, M, s, st, ⟨g, two⟩, rungs⟩ := stop (𝒜.biUnion 𝓜) (max r₀ 1) cR (pow_pos δ0 2) ⟨δ0, δ1⟩
  have r0 : 0 < r := by linarith [le_max_right r₀ 1]
  have light : ∀ᶠ T in 𝒲, Light T ((M.sup (M.copy g)).Z T) v := st.light.mono fun _ h => h.mono fun _ => (excess_mono₃ le_rfl (sup_le_sup_left le_sup_left _)).trans
  obtain ⟨⟨μ, ⟨-, μv⟩, m⟩, ν, -, m'⟩ := And.intro (exists_hasMass st.light) (exists_hasMass light)
  have lo : c * v ≤ ν := ge_of_tendsto m' ((heavy two).mono fun _ => (le_div_iff₀ (Pt.mass_pos _)).2)
  have ν0 := (mul_pos c0 st.pos).trans_le lo
  have μ0 := ν0.trans_le (le_of_tendsto_of_tendsto' m' m fun _ => div_le_div_of_nonneg_right (excess_mono₃ le_rfl (sup_le_sup_left le_sup_left _)) (Pt.mass_pos _).le)
  refine ⟨r, le_of_max_le_left far, _, m'.isGood w ν0 (st.imposes.sup (st.imposes.copy g) fun n => (g.off n).mono_left Set.subset_union_left),
    fun n => Set.disjoint_union_left.2 ⟨st.off n, ((g.off n).mono_left Set.subset_union_right).symm⟩, fun q d x y => ?_, fun Y i => ?_⟩
  · refine (m'.isLow w ν0 unit.line light (st.approx.double w g) st.root grows C0 c0 st.pos lo δ0 (by linarith) l q d x y).mono fun y h i => (h i).trans ?_
    have := (K.scaled u).unit_pos y.2
    gcongr
  refine m.isPure w μ0 top r0 (h Y i).1 (h Y i).2.1 cR (h Y i).2.2 st.off g ν0 (by positivity) (Nat.cast_pos.1 t0)
    (by have := st.pos; grw [μv, ← lo]; field_simp at large ⊢; linarith) ?_
  filter_upwards [m.gen w μ0 .one δ0, (eventually_all_finset (𝒳 Y)).2 fun X x => eventually_imp_distrib_left.2 fun ne => m.gen w μ0 (plain_lift top r0 (formula Y i X x) ne) δ0,
    (eventually_all_finset (𝓜 Y)).2 fun a x => (rungs a (Finset.mem_biUnion.2 ⟨Y, i, x⟩)).elim fun e k => m.steady w μ0 top r0 μv δ0 (by linarith) e k.1 k.2] with y one gen steady
  exact (control Y i _ _ δ (lift_mem _) (Diagonal.tight ..) one gen steady).mono (δL Y i)

end RankTwoForms.Diagonals
