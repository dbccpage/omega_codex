import Gln.GaussianModel.RankTwo.Descent.Frames.EmbeddingLemmaBox
import Gln.GaussianModel.RankTwo.Descent.Module
import Gln.GaussianModel.RankTwo.Heights.Frames.Degrees
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.FrobeniusScaling.PaddingImage

noncomputable section
namespace RankTwoForms.Lift.Near.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Heights Points

variable {Ω Ω' E : Lin} [Tensor Ω] [Tensor Ω'] {X Y : Sys Ω} {z ε δ : ℝ}

theorem embeds_map {k : SubField Ω} {k' : SubField Ω'} (σ : SitedFieldEmbedding Ω Ω') (c : ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), k X → k' (σ X))
    (h : Sys.Embeds k ε X Y) : Sys.Embeds k' ε (σ.sysMap X) (σ.sysMap Y) := by
  obtain ⟨Q', Z, q', z', ⟨Θ, M, B, t, p, e, f⟩, Q, N, A, N', A', q, z, a, b, l, d⟩ := h
  have ne {Q : Ω.Sub Unit} (z : Q ≠ ⊥) : σ Q ≠ ⊥ := by simpa using σ.isometry.injective.ne z
  refine ⟨σ Q', σ.sysMap Z, c _ _ q', ne z', ⟨σ Θ, σ M, σ B, c _ _ t, p.hom σ.toHom, by simpa using congr(σ.sysMap $e), by simp [← f, Galois.map_turn]⟩,
    σ Q, σ N, σ A, σ N', σ A', c _ _ q, ne z, by simpa using congr(σ.sysMap $a), by simp [← b], by simpa, ?_⟩
  simpa only [← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq, Emb.dist_eq, SitedFieldEmbedding.rank_sysMap]

variable (S : GenericSurface Ω) (u : Member)

theorem exists_blocks (p : 0 < z) : ∃ s : ℕ → Multiset Member, S.variety.family.Box (S.prod <| s ·) (fun _ => z) ∧
    ∀ δ > 0, ∀ᶠ n in atTop, Plain δ δ (u.scale · * z) ((s n).map (· * u)) := by
  have a := u.pos 0; have b := u.pos 1
  let w (i) (n : ℕ) := skew (u.scale i * z / n) n
  let m (i : Fin 2) (n) := ![w 0 n, (w 1 n).mirror] i * u⁻¹
  have pos := eventually_gt_atTop (0 : ℕ)
  refine ⟨fun n => .replicate n (m 0 n) + .replicate n (m 1 n), (S.box_members (𝓕 := S.variety.family) (fun _ => rfl) (m := m) (k := fun _ => id)
    (fun _ => Nat.hyperfilter_le_atTop) fun i k => .mono_left ?_ Nat.hyperfilter_le_atTop).congr (.of_forall (by simp)), fun δ d => ?_⟩
  · split
    on_goal 1 => refine tendsto_const_nhds.congr' ?_
    on_goal 2 => refine (tendsto_const_div_atTop_nhds_zero_nat (u.scale i * z / u.scale k)).congr' ?_
    all_goals
      filter_upwards [pos] with n _
      fin_cases i <;> fin_cases k <;> first | contradiction | (simp (disch := positivity) [m, w] <;> field_simp)
  have t : Tendsto (fun n : ℕ => (1 + Real.log n) / n) atTop (𝓝 0) := by
    simpa [add_div] using (tendsto_const_div_atTop_nhds_zero_nat 1).add (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop)
  have small (i) := (tendsto_const_div_atTop_nhds_zero_nat (u.scale i * z)).eventually_le_const d
  filter_upwards [pos, small 0, small 1, (t.const_mul ((u.scale 0 + u.scale 1) * z)).eventually_le_const (u := δ) (by simpa)] with n q x y l
  have h (i) := plain_blocks (δ := u.scale i * z / n) (r := n) (by have := u.pos i; positivity) (Nat.one_le_cast.2 q)
  convert (((h 0 n 0).mono le_rfl x).add ((h 1 0 n).mono le_rfl y)).mono (le_trans (le_of_eq (by simp; field_simp)) l) using 1
  · ext i; fin_cases i <;> simp <;> field_simp
  · simp [m, w, blocks]

variable [Complete Ω]

theorem exists_pad {P : Sys Ω → Prop} (p : 0 < z) (h : ∀ᶠ p in S.variety.pads z, P p.1) (d : 0 < δ) : ∃ (D : Sys Ω) (s : _), P (D * S.prod s) ∧
    D.Over S.const ⊤ ∧ (∀ i, ∀ Λ ≥ 0, (S.height i).tilt ((S.act u).sysMap D) Λ ≤ δ) ∧ Plain δ δ (u.scale · * z) (s.map (· * u)) := by
  obtain ⟨X, x, h⟩ := S.variety.exists_absorbed_pads h
  obtain ⟨s, b, plain⟩ := exists_blocks S u p
  obtain ⟨L⟩ := S.nonempty_layerBase (𝓕 := S.variety.family) (fun _ => rfl) (X := fun j => bif j then (S.prod <| s ·) * X else (S.prod <| s ·))
    (Bool.rec b.even.over (b.even.over.mul x))
  obtain ⟨n, h, o, small, plain⟩ := ((h (L.isPad (j := false) b fun _ => p) (mul_assoc L.O .. ▸ L.absorbed true)).and <| L.box.even.over.and <|
    (eventually_all.2 fun i => L.small _ (div_pos d (u.pos i))).and (Nat.hyperfilter_le_atTop (plain δ d))).exists
  refine ⟨L.O n, s n, h, o, fun i Λ l => ?_, plain⟩
  have k := Diagonals.Scale.tilt_layer S (m := u) (L.s n) (L.prices n).1.le ((L.prices n).1.trans (L.prices n).2).le l i
  rw [← show L.O n = layerOf S.const _ _ _ from L.eq n] at k
  exact k.trans ((le_div_iff₀' (u.pos i)).1 (by simpa using (div_le_iff₀ o.pos).2 (small i).2))

variable [Tensor E] [Complete E] [IsRich E] {S} {j : SitedFieldEmbedding S.const.lin E}

theorem exists_top {a D} (h : Degrees S j a D) : ∃ A, Degrees S j a (sys ⊤ A) ∧ Sys.Incl (surface S j).const 0 D (sys ⊤ A) := by
  obtain ⟨N, A, rfl⟩ := D.exists_rep
  obtain ⟨n, f, p⟩ := Sys.over_sys.1 h.over
  obtain ⟨C, c, i⟩ := (surface S j).rich.exists_isCompl (le_baseConstantPart n)
  have n' := (surface S j).le n; have c' := (surface S j).le c
  have e : N ⊓ (N ⊓ A ⊔ C) = N ⊓ A := by rw [inf_comm, sup_inf_assoc_of_le _ inf_le_left, i.symm.inf_eq_bot, sup_bot_eq]
  have s : N ⊔ (N ⊓ A ⊔ C) = ⊤ := by rw [← sup_assoc, sup_inf_self, i.sup_eq_top]
  have r : exc ⊤ (N ⊓ A ⊔ C) = exc N A := by
    have := rk_sup_add_inf N (N ⊓ A ⊔ C)
    rw [e, s] at this; rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, top_inf_eq]; linarith
  have g : (surface S j).field (N ⊓ A ⊔ C) := Class.sup _ (Class.inf _ n' f) c'
  refine ⟨N ⊓ A ⊔ C, ⟨Sys.over_sys.2 ⟨Class.top _, g, r ▸ p⟩, fun k Λ l => le_trans ?_ (h.tilt k Λ l)⟩,
    ⊤, N, A, _, _, Class.top _, fun e => by simpa [rk_bot] using congrArg rk e, (mul_one _).symm, rfl, le_top, by simp [e], by simp [s]⟩
  rw [Height.tilt_sys _ (Class.top _) g, Height.tilt_sys _ n' f, r, PHom.map_top, top_inf_eq, PHom.map_sup _ (Class.inf _ n' f) c', PHom.map_inf _ n' f]
  grw [tiltHt_sup_neutral l (Height.neutral _ c)]

variable (S j) in
theorem exists_frame {z' : ℝ} (p : 0 < z) (l : z < z') (e : 0 < ε) : ∃ η > 0, ∀ X, Descent.IsBox S z η X → ∀ δ > 0, ∃ A s,
    Degrees S j (fun _ => δ) (sys ⊤ A) ∧ Plain δ δ (u.scale · * z') s ∧
      Sys.Embeds (surface S j).const ε ((fn S j).sysMap ((S.act u).sysMap X)) (sys ⊤ A * prod S j s) := by
  obtain ⟨η, q, h⟩ := exists_embeds e ((one_lt_div p).2 l)
  refine ⟨min (η * z) η, by positivity, ?_⟩
  rintro _ ⟨B, b, rfl⟩ δ d
  obtain ⟨D, s, h, o, t, plain⟩ := exists_pad S u (P := Sys.Embeds S.const ε _) (p.trans l) (h S.variety (Z := 1) p (div_mul_cancel₀ _ p.ne').le
    (fun _ => ⟨p.le, le_rfl⟩) (b.mono (min_le_left ..) (min_le_right ..)) .one fun i => (Height.Exactly.one.tilt_le (by simp) p.le).trans (by positivity)) d
  obtain ⟨φ, f⟩ := exists_change S j
  have eq (X) : φ.sys X = (fn S j).sysMap X := congrArg₂ sys (f _) (f _)
  replace o := (S.over_act (m := u)).2 o
  obtain ⟨A, a, i⟩ := exists_top (j := j) (a := fun _ => δ) ⟨φ.over_sys o, fun i Λ l => (φ.tilt_sys i o l).trans_le (t i Λ l)⟩
  have k := embeds_map (k' := (surface S j).const) (fn S j) (fun _ _ X x => by simp [S.toFun_const x])
    (embeds_map (k' := S.const) (S.act u) (fun _ _ _ => S.const_act u) h)
  have m (s) : (fn S j).sysMap (S.prod s) = prod S j s := by simp [Members.prod, Heights.prod, map_multiset_prod, Members.sys, Function.comp_def]
  simp only [mul_one, map_mul _ D, map_mul _ _ (S.prod _), S.act_prod, m] at k
  exact ⟨A, _, a, plain, (k.trans ((eq _ ▸ i).embeds.mul_right _) e.le).mono (by simp)⟩

end RankTwoForms.Lift.Near.Pads
