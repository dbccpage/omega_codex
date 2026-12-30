import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.Hodge
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SquareTower
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.FiniteRank

noncomputable section

namespace FormsAsCovers.Blur.Dense
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology FormsAsCovers.Blur.True
open QuaternionForms hiding red ulim
open Submodule (span)
open scoped Pointwise

section
variable {K F E ι : Type} [OpField K] [OpField F] [Consts K F] [VField E] {θ θ' ε : ℝ}

theorem exists_finset_Rk_lt {N : Type} [AddCommGroup N] [Module Kᵐᵒᵖ N] {X : Submodule Kᵐᵒᵖ N} {Y : ι → Submodule Kᵐᵒᵖ N} {r} (fg : X.FG) (h : Rk X (⨆ j, Y j) < r) :
    ∃ s : Finset ι, Rk X (⨆ j : s, Y j) ≤ r := by
  obtain ⟨Z, l, g, near⟩ := Rk.exists_fg_near (X := X ⊓ ⨆ j, Y j) (Y := ⊥) (ne_top_of_le_ne_top (Rk_ne_top fg ⊥) (Rk.mono_left inf_le_left)) (tsub_pos_of_lt h).ne'
  obtain ⟨s, k⟩ := ((Submodule.fg_iff_compact Z).1 g).exists_finset_of_le_iSup Y (l.trans inf_le_right)
  exact ⟨s, (Rk.triangle ..).trans ((add_le_add (Rk.self_inf ..).le ((Rk.anti_right (sup_le (k.trans_eq iSup_subtype') bot_le)).trans near.le)).trans (add_tsub_cancel_of_le h.le).le)⟩

theorem thin_span [Fintype ι] (z : F →ₒ E) {f : ι → F} {B : ι → Set F} (lt : θ' < θ) (h : ∀ j, rks θ (z (f j)) ≤ ε) (const : ∀ c, 0 ≤ v (z (emb K F c)))
    (int : ∀ j, ∀ b ∈ B j, 0 ≤ v (z (od b))) : Thin θ' (Fintype.card ι * ε) (z '' span Kᵐᵒᵖ (⋃ j, tens {f j} (B j))) := by
  choose e small low using fun j => thin_single lt (z (ev (f j)))
  obtain ⟨w, dvd, l⟩ := exists_dvd_all .univ e
  have mul {a u : F} (i : 0 ≤ v (z u)) : (∃ b, rks θ' (z a - w * b) ≤ 0) → ∃ b, rks θ' (z (a * u) - w * b) ≤ 0 := fun ⟨b, k⟩ =>
    ⟨b * z u, by rw [map_mul, ← mul_assoc, ← sub_mul]; exact (rks_mul_int_le i ..).trans k⟩
  refine ⟨w, l.trans ((Finset.sum_le_sum (g := fun _ => ε) fun j _ => (small j).trans ?_).trans (by simp)), Set.forall_mem_image.2 fun a m => ?_⟩
  · obtain ⟨g, (k : ev (f j) = _)⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.even (f j)
    simpa [k] using h j
  induction m using Submodule.span_induction with
  | mem a m =>
    obtain ⟨j, m⟩ := Set.mem_iUnion.1 m
    obtain ⟨_, rfl, b, mb, rfl⟩ := mem_tens.1 m
    obtain ⟨c, k⟩ := dvd j (by simp)
    obtain ⟨u, low⟩ := low j _ rfl
    exact mul (int j b mb) ⟨c * u, by rwa [← mul_assoc, ← k]⟩
  | zero => exact ⟨0, by simp⟩
  | add a a' _ _ x y =>
    obtain ⟨⟨b, x⟩, b', y⟩ := x, y
    exact ⟨b + b', by rw [map_add, mul_add, add_sub_add_comm]; exact (rks_add_le ..).trans (add_nonpos x y)⟩
  | smul c a _ x => exact mul (const c.unop) x

theorem Rk_copy_le {A Z : Set F} {w : F} {r} (g : 𝔖) (e : ∀ a ∈ A, od a = g • a) (h : Rk (span Kᵐᵒᵖ (tens 1 A)) (span Kᵐᵒᵖ Z ⊔ ideal K w) ≤ r) :
    Rk (span Kᵐᵒᵖ A) (span Kᵐᵒᵖ ((g⁻¹ • ·) '' Z) ⊔ ideal K (g⁻¹ • w)) ≤ r := by
  have : DistribSMul.toAddMonoidHom F g⁻¹ '' tens 1 A = A := by rw [one_tens, Set.image_congr e, Set.image_image]; simp
  conv_lhs => rw [← this]
  refine (Rk_image_le (MulSemiringAction.toRingHom 𝔖 K g⁻¹) _ (by simp) _ fun x m => ?_).trans h
  obtain ⟨b, m, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
  rw [map_add]; exact Submodule.add_mem_sup (copy_mem_span g⁻¹ ‹_›) ⟨_, smul_mul' ..⟩

theorem le_Rk_null {σ α : Type} [Fintype σ] {d : ℕ} [NeZero d] (X : Tower K F late σ d) (t : σ → ℚ) (P : UltraPower F late → Prop) (D : α → σ → ℝ) {r γ : ℝ} (r0 : 0 < r) (γ0 : 0 < γ)
    (h : ∀ (J : Type) [Fintype J] (f : J → ℕ → F), (∀ j, P (.mk late (f j))) → ∀ᶠ k in late, ∀ᶠ i in late, ∀ a (g : 𝔖) w, ‖w‖ ≤ γ →
      .ofReal (X.κ i * (3 * r)) ≤ Rk (span Kᵐᵒᵖ (X.pad t i)) (span Kᵐᵒᵖ ((g • ·) '' X.row (f · k) a i) ⊔ ideal K w)) :
    r ≤ (Rk (X.Γ (real t)) (⨆ (f) (_ : P f) (a), X.im f (D a))).toReal := by
  refine (ENNReal.ofReal_le_iff_le_toReal (Rk_ne_top (X.fg_Γ _) _)).1 (le_of_not_gt fun lt => ?_)
  obtain ⟨J, le⟩ := exists_finset_Rk_lt (Y := fun p : {f : ℕ → F // P (.mk late f)} × α => X.im (.mk late p.1.1) (D p.2)) (X.fg_Γ (real t)) <| by
    refine lt_of_le_of_lt (Rk.anti_right (iSup₂_le fun f k => iSup_le fun a => ?_)) lt
    obtain ⟨f, rfl⟩ := UltraPower.mk_surjective late f
    exact le_iSup_of_le (⟨f, k⟩, a) le_rfl
  obtain ⟨k, close, many⟩ := (((X.Rk_le_iff (s := fun _ : Unit => 1) (s' := fun j : J => j.1.1.1) (t := fun _ => real t) (t' := fun j => D j.1.2) r0.le).1
    (by rwa [Tower.image_unit, map_one, Tower.im_one]) _ (lt_min r0 γ0)).and (h J (fun j => j.1.1.1) fun j => j.1.1.2)).exists
  obtain ⟨i, ⟨-, w, nw, few⟩, many⟩ := (close.and many).exists
  rw [Tower.row, Set.iUnion_const, approx_rat] at few
  obtain ⟨g, odd⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd (X.finite t i).countable
  have := (many _ g⁻¹ (g⁻¹ • w) (by simpa using nw.trans (min_le_right ..))).trans (Rk_copy_le g odd few)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  linarith [le_of_mul_le_mul_left this (Nat.cast_pos.2 (X.κ_pos i)), min_le_left r γ]

theorem Valuations.Vanishes.copy {Φ : Type} [OpField Φ] [Consts K Φ] {𝓥 : Valuations K F Φ} {Z γ} (h : 𝓥.Vanishes ε Z) (g : 𝔖) (l : ε ≤ γ) :
    𝓥.Vanishes γ ((g • ·) '' Z) := fun E _ z c => by
  obtain ⟨e, n, k⟩ := h E z c
  refine ⟨g • e, by simpa using n.trans l, Set.forall_mem_image.2 fun a m => ?_⟩
  obtain ⟨b, k⟩ := k _ ⟨g⁻¹ • a, by simpa only [Set.image_image, inv_smul_smul, Set.image_id', SetLike.mem_coe] using copy_mem_span g⁻¹ m, rfl⟩
  refine ⟨g • b, ?_⟩
  rw [show z a - g • e * g • b = g • (z (g⁻¹ • a) - e * b) by simp [smul_sub]]
  generalize z (g⁻¹ • a) - e * b = u at k; simpa using k

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} (S : HodgeSquare M) {β : Set (Diagonal.Label n)}

def valuations (β : Set (Diagonal.Label n)) : Valuations (Op (ground 𝓖).k.lin) M.X.F S.F :=
  ⟨S.y, S.x, S.isSquare.y_emb, S.isSquare.x_emb, fun _ _ z => ∃ h ∈ β, S.pair.IsContact z h, fun ⟨_, _, c⟩ => c.right⟩

theorem contacts_le (E) [VField E] (y x) : (valuations S β).contacts E y x → shtukaContacts M β E y x := by
  rintro ⟨z, ⟨h, m, c⟩, rfl, rfl⟩
  have graph (a : Op (Sht (matrices L) n)) : (toOp _ (emb _ M.X.F a)).graph = HodgeSquare.incl M a.graph := by simp [HodgeSquare.incl]
  exact ⟨h, m, _, _, c.near, fun a => ⟨(toOp E).injective (Op.graph_inj.1 (by
    simpa [Contact.graph_value, graph, valuations] using linEmb_graph (z.comp S.y) (emb _ M.X.F (Diagonal.translate h a)))), (toOp E).injective (Op.graph_inj.1 (by
    simpa [Contact.graph_value, graph, valuations] using linEmb_graph (z.comp S.x) (emb _ M.X.F a)))⟩⟩

theorem vanishes_row {ι : Type} [Fintype ι] {f : ι → S.F} {θ ε : ℝ} (lt : 7 / 8 < θ) (h : ∀ j, S.pair.Vanishes β θ ε (f j)) (t i) :
    (valuations S β).Vanishes (Fintype.card ι * ε) (S.tower.row f t i) := fun E _ z ⟨g, m, c⟩ =>
  thin_span z lt (fun j => h j g m c) (fun a => S.isSquare.y_emb a ▸ c.left _) fun j b m => by
    obtain ⟨_, ⟨a, -, rfl⟩, _, ⟨b, -, rfl⟩, rfl⟩ := mem_tens.1 m
    rw [map_mul, ← map_ev, ← map_oddEmbedding, ← map_oddEmbedding, ← map_oddEmbedding, map_mul]
    exact v_mul_nonneg (c.left _) (c.right _)

variable [NeZero (2 * frank n - 2)] {Θ : ℕ → V} (mem : ∀ i, (Θ i).1 ∈ thetas n)

theorem exists_le_Rk (h : (valuations S β).IsThick M.X.tower) : ∃ μ > 0, ∀ t > (0 : ℚ), μ / 3 * (t : ℝ) ^ (2 * frank n - 2) ≤
    (Rk (S.tower.Γ (HodgeSquare.deg (1, t))) (⨆ (f) (_ : S.pair.Nearly β 1 0 f) (D), S.tower.im f (HodgeSquare.deg D))).toReal := by
  obtain ⟨γ, γ0, μ, μ0, h⟩ := h 1 one_pos
  refine ⟨μ, μ0, fun t t0 => ?_⟩
  rw [show HodgeSquare.deg (1, t) = real ![1, t] by ext j; fin_cases j <;> simp [HodgeSquare.deg, real]]
  refine le_Rk_null S.tower ![1, t] (S.pair.Nearly β 1 0) HodgeSquare.deg (by positivity) γ0 fun J _ f near => ?_
  obtain ⟨ε, ε0, c, d⟩ := ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 8)).and
    (((continuous_const_mul (Fintype.card J : ℝ)).tendsto' 0 0 (mul_zero _)).eventually_le_const γ0)).exists_gt
  refine (eventually_all.2 fun j => (Diagonal.Pair.nearly_mk (P := S.pair)).1 (near j) ε ε0).mono fun k null => (h t t0).mono fun i many a g w nw => ?_
  refine le_of_eq_of_le (congrArg _ ?_) (many _ w ((Tower.finite_row (X := S.tower) (f · k) a i).image (g • ·))
    ((vanishes_row S (f := (f · k)) (by linarith) null a i).copy g (by rwa [zero_add])) nw)
  rw [show S.tower.κ i = M.X.tower.κ i * M.X.tower.κ i from rfl, Nat.cast_mul]; ring

set_option maxHeartbeats 400000 in
theorem length_square (D) : (S.square mem).length β 1 D =
    (Rk (S.tower.Γ (HodgeSquare.deg D)) (⨆ (f) (_ : S.pair.Nearly β 1 0 f) (D), S.tower.im f (HodgeSquare.deg D))).toReal := Diagonal.Square.length_eq.trans rfl

theorem isThick_square (h : (valuations S β).IsThick M.X.tower) : (S.square mem).IsThick β := by
  obtain ⟨μ, μ0, h⟩ := exists_le_Rk S h
  refine ⟨1, one_pos, μ / 3 / 2 ^ (2 * frank n - 2), by positivity, (eventually_ge_atTop 1).mono fun s big => ?_⟩
  obtain ⟨t, t0, hi, lo⟩ : ∃ t > (0 : ℚ), t ≤ s ∧ s / 2 ≤ t := let ⟨t, a, b⟩ := exists_rat_btwn (half_lt_self (one_pos.trans_le big)); ⟨t, Rat.cast_pos.1 (lt_trans (by positivity) a), b.le, a.le⟩
  have pos : 0 < μ / 3 * (t : ℝ) ^ (2 * frank n - 2) := by positivity
  calc _ = μ / 3 * (s / 2) ^ (2 * frank n - 2) := by rw [show (S.square mem).d = 2 * frank n - 2 from rfl, div_pow]; ring
    _ ≤ μ / 3 * (t : ℝ) ^ (2 * frank n - 2) := by gcongr
    _ ≤ (S.square mem).length β 1 (1, t) := (h t t0).trans_eq (length_square S mem _).symm
    _ ≤ (S.square mem).length β 1 (1, s) := Diagonal.Square.length_mono subset_rfl le_rfl (Prod.mk_le_mk.2 ⟨le_rfl, hi⟩)

theorem isThick_of_pairs {γ : V} (theta : γ.1 ∈ thetas n) {ι : Type} [Fintype ι] {ψ : ι → Exponent n} (m : ∀ j, (ψ j).val ∈ V)
    (gen : (hodgeOrigin M theta).Generates fun j => M.x ⟨_, m j⟩) :
    ∀ᶠ β in (𝓝 1).smallSets, HasPairs gen.graded (valuations S β).contacts → (S.square mem).IsThick β :=
  eventually_smallSets.2 <| (exists_cell M theta m gen).imp fun _ h => ⟨h.1, fun _ sub pairs => isThick_square S mem <|
    h.2 _ (fun E _ y x c => (contacts_le S E y x c).imp fun _ k => ⟨sub k.1, k.2⟩) pairs⟩

end FormsAsCovers.Blur.Dense
