import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.FibreChain
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.BigFibreRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.LocalStability
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.KernelImageDefinable

noncomputable section

namespace FormsAsCovers.Summit.Products.Steps

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {g t : Point} {τ τ' Λ e m r : ℝ}
  {𝒟 : Family W} {p : Presented W} {L : Leg ι} {R Q q c : ℕ} {S : Stairs 𝒟 (g + p.e none) L.f R} {z : W.Scalar (Dir.fast.by L.f)}

theorem Matches.query {e} {u : W.Endo e} {y : W.Scalar t} {N Z I J I₀ Y G} (h : Matches g (u.comp y.endo) N I J r) (row : g + (e + t) = G) (fine : 𝒟.IsFine)
    (a : 𝒟.Def G I) (b : 𝒟.Def G J) (l : I ≤ J) (k : 𝒟.Def (g + e) Y) (le : y.endo.map I₀ ≤ I) (near : gap (g + e) (u.map ↓Z ⊔ I₀) Y ≤ r) :
    ∃ Y ∈ Set.Icc I J, 𝒟.Def G Y ∧ gap G ((u.comp y.endo).map ↓(Z ⊔ N) ⊔ I) Y ≤ 3 * r := by
  rw [← add_assoc] at row; subst row
  refine ⟨(y.endo.map Y ⊔ I) ⊓ J, ⟨le_inf le_sup_right l, inf_le_right⟩, (k.map_sup fine (add_eq_zero.1 h.slow).2 (fine.scalar y) a).inf b, ?_⟩
  have x := (gap_sup _ _ I _ I).trans (add_le_add ((add_le_add (y.excess_scalar_map_le ..) (y.excess_scalar_map_le ..)).trans near) gap_self.le)
  rw [y.endo.gc.l_sup, sup_assoc, sup_of_le_right le, ← u.map_comp] at x
  generalize u.comp y.endo = v at h x
  have n := h.excess_map_principal_le
  have top := (excess_mono₂ (sup_le_sup_right (v.gc.monotone_l (down_mono (le_top (a := Z ⊔ N)))) I) le_rfl _).trans ((excess_le_gap₂ ..).trans h.onto)
  rw [← add_assoc] at n top; rw [gap] at x ⊢
  grw [excess_inf_right_le₂, top, principal_sup, v.gc.l_sup, sup_right_comm _ _ I, excess_sup_left_le]
  linarith [excess_mono₂ (le_refl (v.map ↓N)) (le_sup_right (a := y.endo.map Y) (b := I)) (g + e + t),
    excess_mono₂ (inf_le_left (a := y.endo.map Y ⊔ I) (b := J)) (le_sup_left (a := v.map ↓Z ⊔ I) (b := v.map ↓N)) (g + e + t)]

structure FibreNearFirmStep (𝒟 : Family W) (p : Presented W) (L : Leg ι) (q c Q j : ℕ) (g : Point) (u : W.Endo t) (I J : W.Part) (τ r : ℝ) : Prop where
  shadow : Shadow 𝒟 Q g u (L.small p.ker j) I J r
  firm : τ ≤ r ∧ 𝒟.NoLowSlopeAbove (g + t) I τ ∧ 𝒟.NoLowSlopeAbove (g + t) J τ
  query (s : Query 𝒟 p L q c) : letI Z := s.part (L.small p.ker j) j ⊔ L.small p.ker j
    IsLinear g Z ∧ ∃ Y ∈ Set.Icc I J, 𝒟.Def (g + t) Y ∧ gap (g + t) (u.map ↓Z ⊔ I) Y ≤ r
  seen : Framed 𝒟 p g (L.point W j) (2 * τ) ∧ ∀ ⦃Z⦄, Seen 𝒟 (g + p.e none) ((p.u none).push Z ⊔ floor 𝒟 p (L.point W j)) (4 * (2 * τ)) →
    ∃ Y ∈ Set.Icc I J, 𝒟.Def (g + t) Y ∧ gap (g + t) (u.map ↓(Z ⊔ L.small p.ker j) ⊔ I) Y ≤ r

theorem hulled {q' j b n τ₀} {Z : ℕ → W.Part} (pos : 0 < q') (level : ∀ a ≤ q' * q, Level (L.point W j) S (grid (q' * q) a b 0) τ) (l : n < R) (τ0 : 0 < τ)
    (cover : ∀ a ≤ q' * q, Covering S (grid (q' * q) a b 0) τ₀) (deep : (8 * c + 12) * τ₀ ≤ τ) (small : (R + 20) * τ ≤ r) {o} (eq : grid (q' * q) 0 b 0 = o) (slow : 1 ≤ g .slow) (le : S.chain (L.point W j) o ≤ Z) (mono : Monotone Z)
    (firm : ∀ n, 𝒟.Def (g + p.e none + (L.up R + o)) (Z n) ∧ 𝒟.NoLowSlopeAbove (g + p.e none + (L.up R + o)) (Z n) τ)
    (near : ∀ a ≤ q' * q, letI T := 𝒟.span (tick .one (q' * q) a); letI Y := S.chain (L.point W j) o
      skew (g + p.e none + (L.up R + o) + tick .one (q' * q) a) (T (Y n)) (T (Y (n + 1))) (T (Z n)) (T (Z (n + 1))) ≤ r) (big : 20 ≤ Λ) :
    FibreNearFirmStep 𝒟 p L q c (q' * q) j (g + L.up (n + 1) + o) (mover (L.point W j) p R n) (Z n) (Z (n + 1)) τ (Λ * r) := by
  replace level a (k : a ≤ q' * q) : Level (L.point W j) S (o + tick .one (q' * q) a) τ := by convert level a k using 1; simp [← eq, grid, add_comm]
  have fine := (level 0 (by simp)).fine; have row := mover_row L l g o (p.e none)
  have : 0 ≤ R * τ ∧ 0 ≤ c * τ := ⟨by positivity, by positivity⟩
  have r0 : 0 ≤ r := by linarith
  have := mul_le_mul_of_nonneg_right big r0
  have plain a i : W.plain.Def (g + L.up (n + 1) + o + tick .one (q' * q) a + (p.e none + L.up (R - (n + 1)))) (𝒟.span (tick .one (q' * q) a) (Z i)) := by
    rw [add_right_comm _ (tick .one _ a), row]; exact fine.plain ((firm i).1.span fine rfl)
  have rows a k := (((level a k).spans l).enlarge (plain a n) (plain a _) (𝒟.span_mono _ (le n)) (sup_le (𝒟.span_mono _ (le _)) (𝒟.span_mono _ (mono n.le_succ)))).mono
    (r' := 3 * r) (by rw [add_right_comm _ (tick .one _ a), row]; exact (add_le_add le_rfl (near a k)).trans (by linarith))
  rw [← L.fibre_single] at rows; rw [← row] at firm
  have shadow : Shadow 𝒟 (q' * q) (g + L.up (n + 1) + o) (mover (L.point W j) p R n) (L.small p.ker j) (Z n) (Z (n + 1)) (3 * r) :=
    ⟨by linarith, le_add_right (le_add_right slow), (firm _).imp_right (·.mono (by linarith)), (firm _).imp_right (·.mono (by linarith)), mono n.le_succ, rows⟩
  refine ⟨shadow.mono (by linarith), ⟨by linarith, (firm _).2, (firm _).2⟩, fun s => ?_, ?_⟩
  swap
  · have near : Covering S o τ := (show o + tick .one (q' * q) 0 = o by simp) ▸ (level 0 (by simp)).near
    have h := (near n (by omega)).framed (y := L.point W j) (by rw [add_assoc, up_succ]; exact near (n + 1) (by omega)) rfl (map_spans fine _ (up_succ L _ _) _)
    rw [show g + (L.up n + o) + Dir.fast.by L.f = g + L.up (n + 1) + o by rw [add_assoc, up_succ, add_assoc]] at h
    refine h.imp_right fun h V seen => ?_
    obtain ⟨Y, k, close⟩ := h seen
    exact ((shadow.first fine).query rfl fine (firm _).1 (firm _).1 shadow.le k (le_sup_left.trans ((step_lower _ S fine l o).trans_le ((ite_eq_left l.le).ge.trans (le n))))
      (close.trans (by linarith))).imp fun _ => .imp_right <| .imp_right (·.trans (by linarith))
  have := exists_query (g := g + L.up n + o) (τ := τ₀) (A := fun i a => 𝒟.span (L.up (n + i) + (o + grid q a 0 0)) S.A)
    (Z := fun i a => 𝒟.span (L.up (n + i) + (o + grid q a 0 0)) S.Z) (fun i m a k => by
      have := cover (q' * a) (by gcongr) (n + i) (by omega)
      rw [show grid (q' * q) (q' * a) b 0 = o + grid q a 0 0 by rw [← grid_mul pos q, ← eq, grid_add]; simp] at this
      convert this using 1; rw [L.up_add]; abel) j (fun i a => map_spans fine _ (up_succ L _ _) _) s
  simp only [show grid q 0 0 0 = 0 by simp [grid], add_zero] at this
  rw [add_right_comm _ o, add_assoc g, ← L.up_add] at this
  obtain ⟨lin, Y, k, close⟩ := this
  obtain ⟨Y, m, k, close⟩ := (shadow.first fine).query rfl fine (firm _).1 (firm _).1 shadow.le k
    (le_sup_left.trans ((step_lower _ S fine l o).trans_le ((ite_eq_left l.le).ge.trans (le n)))) (close.trans (by linarith))
  exact ⟨lin.sup (shadow.first fine).linear, Y, m, k, close.trans (by linarith)⟩

theorem summed_second {C D} (reg : 𝒟.Reg F.second 1 C D) (level : ∀ a ≤ Q, ∀ b ≤ 2 * Q, Level z S (grid Q a b 0) τ) (h : S.IsRegular z Q m e τ) (slow : 1 ≤ g .slow)
    (τ0 : 0 < τ) (tiny : Summed Λ e R 0 fun _ x => 2 * ((R + 20) * τ) ≤ x) (pos : 0 < Q) (card : (2 * Q : ℕ) + 1 ≤ Λ) (const : |C| ≤ Λ)
    (costs : ∀ t ∈ Iic (2 * Q), |D (t / (2 * Q))| * (F.r₂ + 5) + 2 ^ (F.r₂ + 3) ≤ Λ) : Summed Λ e R 7 fun n x => ∀ a ≤ Q, ∀ s ≤ Q, ∀ b, ∀ t > 0,
      b + (F.r₂ + 1) * t ≤ 2 * Q → fault (W.vertex F.second (t / (2 * Q))) (g + L.up (n + 1) + grid Q a b s) (p.ker ⊔ z.endo.push ⊤) ⊤ ≤ x := by
  have few : Q + 1 ≤ Λ := le_trans (by norm_cast; omega) card
  refine .all few fun a la => .all few fun s ls => ?_
  have fine := (level a la 0 (by simp)).fine; have le := (tick_le ls).trans slow
  obtain ⟨mono, isDef⟩ := chain_spec z S fine (o := grid Q a 0 0) (by simp [grid])
  have later n := fine.slow (s / Q) (isDef n)
  have one : Power Λ e 0 e := { tiny.choose_spec.1 with le := by simp }
  refine (tiny.and (Summed.all card fun i l => Summed.of_le (((one.mul (c := 2) (by linarith [one.big])).mul const).of_le
    ((reg.chain R (tick_le l) mono later).trans ?_)) fun _ _ => reg.nonneg ..)).mul fun n l x x0 k b t t0 fit => ?_
  · refine mul_le_mul (le_abs_self C) ?_ (add_nonneg (sum_nonneg fun _ _ => 𝒟.kernel_nonneg ..) (𝒟.kernel_nonneg ..)) (abs_nonneg C)
    grw [← h.second a la, mul_sum, ← show S.chain z (grid Q a 0 0) (R + 1) = ⊤ from ite_eq_right (by simp), ← sum_range_succ]
    exact sum_le_sum fun n _ => ((isDef n).kernel_slow (isDef _) fine rfl _).trans_le (ratio_le (le_add_right (le_add_right le)) (𝒟.kernel_nonneg ..))
  have cast (j : ℕ) : (b / (2 * Q) + j * (t / (2 * Q)) : ℚ≥0) = ↑(b + j * t) / ↑(2 * Q) := by push_cast; ring
  rw [← mover_row L l, add_right_comm _ _ (Dir.slow.by _)] at later k
  rw [show g + L.up (n + 1) + grid Q a b s = g + L.up (n + 1) + grid Q a 0 0 + tick .slow Q s + Dir.two.by (b / (2 * Q)) by simp [grid]; abel]
  refine (fault_source (u := mover z p R n) reg fine (later n) (later _) (mono n.le_succ) (by positivity) (le_of_eq_of_le (by push_cast; ring) (tick_le fit))
    (lt_of_lt_of_le (by positivity) k.1) fun j m => ?_).trans (mul_le_mul_of_nonneg_right (costs t (mem_Iic.2 (by nlinarith))) x0)
  have lb : b + j * t ≤ 2 * Q := by grw [m, fit]
  rw [cast]; refine ⟨?_, k.2 _ lb⟩
  rw [add_right_comm _ (tick .slow Q s)]
  exact ((Level.spans (by convert level a la _ lb using 1; simp [grid]) l).matches_add_slow (le_add_right (le_add_right (le_add_right le)))).mono k.1

theorem exists_sound [NeZero d] (U : Setup F) {q'} (pos : 0 < q') (large : F.r₂ < q' * q) (k : ℚ≥0 → ℕ) : ∃ C ≥ (1 : ℝ), ∀ {W : Stage F} {𝒟 : Family W} [U.Fits 𝒟] {p : Presented W}
    {L : Leg ι} {g} {R c : ℕ} {m e τ τ₀ : ℝ} {S : Stairs 𝒟 (g + p.e none) L.f R}, letI Q := q' * q; 𝒟.IsReg F.second U.C (U.D F.r₂) → (∀ t ≤ 1, 𝒟.Embeds .one (4 * (d + 1))⁻¹ t (k t)) → p.Has g →
    1 ≤ g .slow → 0 < τ → (R + 1) * (2 * ((R + 20) * τ)) ≤ e → (∀ j, ∀ a ≤ Q, ∀ b ≤ 2 * Q, Level (L.point W j) S (grid Q a b 0) τ) →
    (∀ j, S.IsRegular (L.point W j) Q m e τ) → (∀ a ≤ Q, ∀ b ≤ 2 * Q, Covering S (grid Q a b 0) τ₀) → (8 * c + 12) * τ₀ ≤ τ →
    ∃ (r : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → ℕ → W.Part), (∀ j, ∑ n ∈ range R, r n j ≤ C * e) ∧
      (∀ n < R, Sound L p.ker (g + L.up (n + 1)) Q k (r n) ∧
        ∀ j, ∀ x ≥ r n j, ∀ b ≤ Q, FibreNearFirmStep 𝒟 p L q c Q j (g + L.up (n + 1) + grid Q 0 b 0) (mover (L.point W j) p R n) (Z j b n) (Z j b (n + 1)) τ x) ∧
      ∀ Δ : Deform F, Δ.toSetup = U → ∀ l ∈ Set.Icc (0 : ℝ) (3 * (d + 1)), ∀ j, S.IsTight Δ l (L.point W j) Q e → ∃ v : ℕ → ℝ, ∑ n ∈ range R, v n ≤ C * e ∧
        ∀ n < R, 0 ≤ v n ∧ ∀ x ≥ v n, ∀ b ≤ Q, Δ.IsTight 𝒟 l (g + p.e none + (L.up R + grid Q 0 b 0)) (Z j b n) (Z j b (n + 1)) x := by
  have ev (x : ℝ) := eventually_ge_atTop x
  obtain ⟨C, hulls⟩ := exists_hulls U
  obtain ⟨Λ, big, cΛ, card, const, c₁, c₂, c₃⟩ := ((ev 20).and <| (ev |C|).and <| (ev ((2 * (q' * q) : ℕ) + 1)).and <| (ev (4 * |U.C 1|)).and <|
    ((eventually_all_finset (Iic (q' * q))).2 fun t _ => ev (|U.D F.r₁ 1 (t / (q' * q : ℕ))| * (F.r₁ + 5) + 2 ^ (F.r₁ + 3))).and <|
    ((eventually_all_finset (Iic (2 * (q' * q)))).2 fun t _ => ev (|U.D F.r₂ 1 (t / (2 * (q' * q : ℕ)))| * (F.r₂ + 5) + 2 ^ (F.r₂ + 3))).and <|
    (eventually_all_finset (Iic (q' * q))).2 fun a _ => ev (2 * k (a / (q' * q : ℕ)) + 2)).exists
  refine ⟨Λ ^ 12, one_le_pow₀ (by linarith), fun {W 𝒟} fits p L g R c m e τ τ₀ S second embeds has slow τ0 small level regular cover deep => ?_⟩
  have e0 : 0 < e := lt_of_lt_of_le (by positivity) small
  have one : Power Λ e 0 e := ⟨big, e0.le, by simp⟩
  have few : (q' * q : ℕ) + 1 ≤ Λ := le_trans (by norm_cast; omega) card
  have : 0 ≤ R * τ ∧ 0 ≤ c * τ ∧ 0 ≤ R * ((R + 20) * τ) := ⟨by positivity, by positivity, by positivity⟩
  have tiny := Summed.of_le (R := R) (r := fun _ => 2 * ((R + 20) * τ)) (one.of_le (by rw [sum_const, card_range, nsmul_eq_mul]; linarith)) fun _ _ => by positivity
  have cost := ((one.mul (c := 2) (by linarith)).mul cΛ).of_le (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have first j b (lb : b ≤ q' * q) : ∃ Z : ℕ → W.Part, Summed Λ e R 5 (fun n => FibreNearFirmStep 𝒟 p L q c (q' * q) j (g + L.up (n + 1) + grid (q' * q) 0 b 0)
      (mover (L.point W j) p R n) (Z n) (Z (n + 1)) τ) ∧ ∀ Δ : Deform F, Δ.toSetup = U → ∀ l ∈ Set.Icc (0 : ℝ) (3 * (d + 1)), S.IsTight Δ l (L.point W j) (q' * q) e →
        Summed Λ e R 2 fun n => Δ.IsTight 𝒟 l (g + p.e none + (L.up R + grid (q' * q) 0 b 0)) (Z n) (Z (n + 1)) := by
    obtain ⟨mono, isDef⟩ := chain_spec (L.point W j) S fits.fine (o := grid (q' * q) 0 b 0) (by simp [grid])
    obtain ⟨u, sum, lasts⟩ := (regular j).lasts b lb
    obtain ⟨Z, le, up, firm, near, tight⟩ := hulls (e := 2 * e) mono isDef (ite_eq_right (by simp)) lasts (by linarith) τ τ0
    refine ⟨Z, (tiny.and (Summed.all few fun a l => .of_le (cost.of_le (near _ (tick_le l))) fun _ _ => add_nonneg (excess_nonneg₃ ..) (excess_nonneg₃ ..))).mul
      fun n l x _ h => hulled pos (level j · · b (by omega)) l τ0 (cover · · b (by omega)) deep (by linarith [h.1]) rfl slow le up firm h.2 big, fun Δ eq l mem h => ?_⟩
    obtain ⟨v, sum, h⟩ := h b lb
    obtain ⟨v, sum, h⟩ := tight (v := v) eq l mem (fun n m => by simpa only [Stairs.chain, m.le, Nat.add_one_le_iff, m, ↓reduceIte] using! h n m) (by linarith)
    exact ⟨v, cost.of_le sum, fun n m => ⟨by simpa using (h n m).least (firm n).1 le_rfl (up n.le_succ), fun x k =>
      ⟨fun N a b c => by linarith [(h n m).least a b c], by linarith [(h n m).top]⟩⟩⟩
  choose! Z first tight using first
  obtain ⟨reg⟩ := second.reg one_pos le_rfl
  choose r sum all using fun j => (Summed.all few (first j)).and (summed_second reg (level j) (regular j) slow τ0 (tiny.imp fun _ _ _ _ h => by linarith) large.pos card
    (by linarith [abs_nonneg (U.C 1)]) c₂)
  refine ⟨fun n j => Λ ^ 2 * r j n, Z, fun j => ((((sum j).mul le_rfl (by linarith)).mul le_rfl (by linarith)).of_le (by rw [← mul_sum]; linarith)).mono.le,
    fun n l => ?_, fun Δ eq l mem j h => (Summed.all few (tight j · · Δ eq l mem h)).elim fun v h => ⟨v, h.1.mono.le, h.2⟩⟩
  have r0 j := (all j n l).1; have h j := (all j n l).2 _ le_rfl
  have up {x} (l : x ≤ Λ) j : x * r j n ≤ Λ ^ 2 * r j n := mul_le_mul_of_nonneg_right (by nlinarith only [l, big]) (r0 j)
  have le j : r j n ≤ Λ ^ 2 * r j n := by linarith [up big j, r0 j]
  refine ⟨⟨lt_add_of_pos_of_le (has.1 _) (by simp [Leg.up, add_mul]), le_add_right slow, large, fun j => (r0 j).trans (le j),
    fun j => by simpa [grid] using (((h j).1 0 (by simp)).shadow.first fits.fine).linear, fun j b lb => ((h j).1 b lb).shadow.regular big large.pos const c₁,
    fun j a la s ls b t p fit => ?_, fun a la b lb => ?_⟩, fun j x k => ((all j n l).2 x ((le j).trans k)).1⟩
  · rw [Leg.small, L.fibre_single]; exact ((h j).2 a la s ls b t p fit).trans (le j)
  · obtain ⟨s, card, key⟩ := exists_torsion (fun j => ((h j).1 b lb).shadow) large.pos la (embeds _ (tick_le la))
    exact ⟨s, card, fun j => le_of_eq_of_le (by congr 1; simp only [grid, tick, Nat.cast_zero, zero_div, Dir.by, Pi.single_zero]; abel) ((key j).trans (up (c₃ a (mem_Iic.2 la)) j))⟩

end FormsAsCovers.Summit.Products.Steps
