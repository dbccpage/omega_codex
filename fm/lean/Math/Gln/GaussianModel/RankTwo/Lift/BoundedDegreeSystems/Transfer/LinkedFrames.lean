import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Transfer.Basic
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.ExactFrames.Basic
import Gln.GaussianModel.RankTwo.Heights.Frames.Links.Basic
import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesAtLeg
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Hull

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Set Lift Heights

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {X Y : K.Mod Unit} {v : Weight P} {H k μ ζ θ : ℝ}

theorem Lift.Amb.Valid.share_le_len {N B : Amb K P} [v.IsMean] (n : N.Valid) (b : B.Valid) (d : Disjoint N.sites B.sites) (p : 0 ≤ μ) (i : k ∈ Icc 0 H)
    (h : v.lengthDeficit μ B.source (vanish B.source B.kernel fun _ => H) ≤ H * ζ * μ * B.rank) (l : X ≤ N.source) (x : N.source ≲ X)
    (o : Lies B.sitesᶜ X) (ly : Y ≤ X * B.source) (y : X * B.source ≲ Y) :
    μ * (N * B).rank * (N.share v k X - (N * B).share v k Y - H * ζ) ≤ len (X * B.source) Y := by
  obtain ⟨S, _, c, _⟩ := Lies.exists_countable o
  have H0 := i.1.trans i.2; have := n.rank_pos; have := n.kernel_on; have := b.kernel_on; have := b.integral; have := n.integral
  have e {N : Amb K P} (n : N.Valid) (θ X) : v.lenShare (vanish N.source N.kernel fun _ => θ) X = N.rank * N.share v θ X :=
    (mul_div_cancel₀ _ n.rank_pos.ne').symm
  let M : Amb K P := { N with sites := N.sites ∪ S, source := X }
  have m : M.Valid := ⟨n.countable.union c, Lies.inr ‹_›, fun z => On.inl (n.kernel_on z), l.trans n.integral,
    fun z => (congrArg (exc · _) (le_antisymm (span.mono l) x.span_le)).trans (n.rank_eq z), n.rank_pos, n.deg_nonneg⟩
  have d' : Disjoint M.sites B.sites := by dsimp only [M]; sites
  have le : X * B.source ≤ (N * B).source := by amb
  have h₁ := v.mul_lenHull_le_of_lenShare (Z := X) (M := B.source) (B := vanish B.source B.kernel fun _ => H) (y := N.rank) (ε := 0)
    (C := vanish (M * B).source (M * B).kernel fun _ => H) b.countable μ (fun z => by
      rw [vanish, ← mul_eq_smul, mul_sup_eq, mul_twist, mul_sub_eq]; exact sup_le_sup_left (sub.mono (inf_le_right.trans le_sup_right)) _)
    (fun J l o => by rw [e b, e (m.mul b d'), ← mul_eq_smul, share_source_mul v M B H J]; simp [M, mul_assoc]) b.lies (by unfold vanish; sites)
  have h₂ := v.lengthDeficit_mono (M := (M * B).source) (B := vanish (M * B).source (M * B).kernel fun _ => H)
    (C := vanish (N * B).source (N * B).kernel fun _ => k) (le_refl μ) fun z => sup_le_sup_right (twist_le_twist i.2 le) _
  have h₃ := v.mul_lenShare_quot_le μ (X * B.source) Y (vanish (N * B).source (N * B).kernel fun _ => k)
  rw [v.lenShare_quot ly _, e (n.mul b d), e (n.mul b d), share_mul_source v N B k X] at h₃
  nth_rw 2 [Weight.lengthDeficit] at h₂
  rw [e (m.mul b d'), share_source v (M * B) H] at h₂
  rw [Weight.lengthDeficit, e b, share_source v B H] at h
  simp only [Weight.IsMean.mass_eq, mul_rank, mul_source, M, ← mul_eq_smul] at h h₁ h₂ h₃ ⊢
  nlinarith

namespace Heights.Space
variable {N G : Space K P}

theorem share_restrict (l : X ≤ N.lat) (v : Weight P) (U θ) : N.amb.share (v.restrict U) θ X = N.share v (U.indicator fun _ => θ) X := by
  simp only [share_amb_eq_share_const, share, Weight.lenShare, Weight.restrict_apply]; congr 2 with z
  by_cases h : z ∈ U
  · simp [h, vanish, ValuedField.vanish]
  · simp [h, vanish, ValuedField.vanish, twist_zero, len_of_le (l.trans le_sup_left)]

theorem indicator_mem (h : θ ∈ Icc 0 H) (U : Set P) (z) : U.indicator (fun _ => θ) z ∈ Icc 0 H := by
  by_cases k : z ∈ U <;> simp [k, h.1, h.2, h.1.trans h.2]

protected theorem IsConst.amb (g : G.IsConst) : G.amb.IsConst := ⟨g.1.amb, by rw [g.2]; simp [amb, Amb.const, const]⟩

end Heights.Space
end

namespace Heights.Huge.Multiplier
open Space
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j}
  {N N' G G' V B : Space ℋ.K ℋ.Q.P} {R : ℋ.K.Sub Unit} {X : ℋ.K.Mod Unit} {𝒰 : Set (Set ℋ.Q.P)} {H η c e κ a b A ε ζ μ : ℝ}

theorem below (h : ℋ.Multiplier N N' R H η c) (l : X ≤ N.lat) (s : 2 * η * H ≤ e) : N.amb.Below N'.amb ℋ.Q.w ℋ.γ H e X (N.carry N' R H X) :=
  ⟨carry_le, ⟨H, twist_le_carry h.nonneg⟩, fun _ v _ t => (h.share_le v (fun _ => t) l le_rfl).trans (add_le_add le_rfl s)⟩

theorem colen_le (h : ℋ.Multiplier N N' R H η c) (x : N.lat ≲ X) (k : 0 < κ) (f : c ≤ e * κ) :
    N'.amb.colen κ (N.carry N' R H X) ≤ N.amb.colen κ X + e := by
  have := h.valid'.rank_pos
  simp only [Amb.colen, amb_source, amb_rank, h.rank_eq]
  grw [h.fills.len_carry_le h.nonneg x, f]; apply le_of_eq; field_simp

theorem passes (h : ℋ.Multiplier N N' R H η c) (v : V.Valid) (d : Disjoint N.sites V.sites) (k : 0 < κ) (s : 2 * η * H ≤ e) (f : c ≤ e * κ) :
    N.amb.Passes N'.amb V.amb ℋ.Q.w ℋ.γ κ κ H e := fun X J l x o => by
  have d' := h.sites_eq ▸ d; have := h.valid.amb; have := v.amb; have := h.valid'.rank_pos; have := v.rank_pos
  have : Disjoint N.amb.sites V.amb.sites := d
  have le : X * V.amb.source ≤ (N.amb * V.amb).source := by amb
  rw [mul_comm _ V.amb, ← ambient_mul_of_disjoint v h.valid d.symm, mul_comm X] at le ⊢
  rw [mul_comm _ V.amb, ← ambient_mul_of_disjoint v h.valid' d'.symm]
  refine fun l' j => ⟨_, _, h.below l s, (h.mul v d.symm).below l' s, Lies.mono (h.lies_carry o) (union_subset d.subset_compl_right le_rfl),
    h.colen_le x k f, ?_⟩
  simp only [amb_source, amb_rank, Space.mul_rank, h.rank_eq]
  grw [mul_comm _ V.lat, h.mul_carry v d.symm o, len_carry_carry (X := V.lat * X) (.trans (.of_le le) j)]

section
variable (h : ℋ.Multiplier (N * G) (N' * G') R H η c) (n : N.Valid) (n' : N'.Valid) (g : G.IsConst) (g' : G'.IsConst)
  (d : Disjoint N.sites G.sites) (d' : Disjoint N'.sites G'.sites) (k : 0 < κ) (s : 2 * η * H ≤ e) (f : c ≤ e * κ) (e0 : 0 ≤ e) (la : a ≤ H) (lb : b ≤ H)
include h n n' g g' d d' k s f e0 la lb

theorem hulls (x : N'.toSample₂.Hulls ℋ.Q.w ℋ.γ 𝒰 κ a b H ε) : N.toSample₂.Hulls ℋ.Q.w ℋ.γ 𝒰 κ a b H (ε + (1 + 3 * H ^ 2) * e) := by
  have := ℋ.Q.w.nonempty; replace x := x _ n' rfl
  have lo := Amb.LowerHalf.mul_const @x.lower n'.amb g'.amb d'
  have up := Amb.UpperHalf.mul_const @x.upper n'.amb g'.amb d'
  rw [← ambient_mul_of_disjoint n' g'.1 d'] at lo up
  replace lo := lo.of_passes (h.passes .one (by simp) k s f) rfl la lb e0 le_rfl
  rw [ambient_mul_of_disjoint n g.1 d] at lo
  refine n.hulls_iff.2 ⟨@(lo.of_passes (g.amb.passes n.amb .one (by simp) (by simpa) k) rfl la lb le_rfl (by simp)), @(Amb.UpperHalf.of_const ?_ n.amb g.amb d)⟩
  rw [← ambient_mul_of_disjoint n g.1 d]; intro U m t u i o p
  obtain ⟨I, l, w, _, _, _⟩ := up u i o p
  have y := h.symm.below l s; have := y.share ℋ.γ (by simp) t i; have := h.symm.colen_le w k f
  have z := h.symm.share_le w_mem (indicator_mem ⟨p.1, p.2.trans i.2⟩ U) l le_rfl
  rw [← share_restrict l, ← share_restrict carry_le] at z
  have : 0 ≤ H ^ 2 * e := by positivity
  exact ⟨_, y.le, y.within, by linarith, by linarith, by linarith⟩

theorem matched {Y} (x : N'.toSample₂.Matches Y ℋ.γ κ a b A H ε) (lA : A ∈ Icc 0 H) : N.toSample₂.Matches Y ℋ.γ κ a b A H (ε + (H + 6 * H ^ 3) * e) := by
  have := ℋ.Q.w.nonempty; rintro M W m w o p rfl
  obtain ⟨V, v, t, -, q⟩ := Space.exists_off (congrFun w.rank_toSample) w.rank_pos h.valid.countable
  have ⟨t₁, t₂⟩ := disjoint_union_left.1 t; have ⟨t₃, t₄⟩ := disjoint_union_left.1 (h.sites_eq ▸ t : Disjoint (N' * G').sites _)
  refine (n.matches_iff v t₁).2 ?_ M W m w o p q.symm
  replace x := (x _ V n' v t₃ rfl q).mul_const n'.amb v.amb g'.amb t₃ (d'.union_left t₄.symm)
  rw [← ambient_mul_of_disjoint n' g'.1 d'] at x
  replace x := x.of_passes (h.passes v t k s f) la lb lA e0 le_rfl
  rw [ambient_mul_of_disjoint n g.1 d] at x
  exact x.of_passes (w := ℋ.γ) (g.amb.passes n.amb v.amb t₁ (d.union_left t₂.symm) k) la lb lA le_rfl (by simp)

end

theorem maximum (h : ℋ.Multiplier (N * B) (N' * G') R H η c) (n : N.Valid) (n' : N'.Valid) (b : B.Valid) (g' : G'.IsConst)
    (d : Disjoint N.sites B.sites) (d' : Disjoint N'.sites G'.sites) (bal : B.toSample₂.BalancedAt ℋ.γ H ζ μ) (p : 0 < μ) (H0 : 0 < H) (f : c ≤ e * μ)
    (x : N'.toSample₂.Maximum ℋ.Q.w ℋ.γ 𝒰 H ε) : N.toSample₂.Maximum ℋ.Q.w ℋ.γ 𝒰 H (ε + 4 * η * H + e + H * ζ) := by
  have := ℋ.Q.w.nonempty; refine n.maximum_iff.2 fun U u t i X₀ l₀ => ?_
  replace x := (x _ n' rfl).mul_const n'.amb g'.amb d'
  rw [← ambient_mul_of_disjoint n' g'.1 d'] at x
  have k : ℋ.Q.w.prob U * t ∈ Icc 0 H := ⟨mul_nonneg (Weight.prob_nonneg ..) i.1, (mul_le_of_le_one_left i.1 (Weight.prob_le_one ..)).trans i.2⟩
  obtain ⟨X, l, w, o, -, s⟩ := n.amb.exists_off b.countable d.symm (sup_le l₀ (twist_le _ H0.le)) ⟨H, le_sup_right⟩
  replace s (v) {θ} (t : θ ≤ H) : N.amb.share v θ X = N.amb.share v θ X₀ := by
    rw [s, Amb.share, v.lenShare_sup_of_le fun _ => le_sup_of_le_left (twist_le_twist t le_rfl)]; rfl
  have le : X * B.lat ≤ (N * B).lat := by
    have := n.lies; have := b.lies; rw [lat_mul n b d]; gcongr; exact l
  set X' := (N * B).carry (N' * G') R H (X * B.lat)
  have y := h.symm.below (X := X') carry_le le_rfl
  have h₁ := n.amb.share_le_len (Y := X * B.lat ⊓ (N' * G').carry (N * B) R H X') b.amb d p.le k (b.balancedAt_iff.1 bal) l w o inf_le_left
    (.inf (.of_le le_rfl) (.trans (.of_le le) y.within))
  have h₂ := h.fills'.len_le H0.le le
  rw [null_comm, ← len_carry le] at h₂
  have h₃ := h.symm.share_le (X := X') γ_mem (fun _ => k) carry_le (inf_le_right (a := X * B.lat))
  have h₄ := x U u t i X' carry_le
  have h₅ := h.share_le w_mem (indicator_mem i U) le le_rfl
  rw [share_mul_right n b d _ _ o (.of_le l), ← share_restrict l, ← share_restrict carry_le] at h₅
  rw [← ambient_mul_of_disjoint n b d, amb_source, len_inf, amb_rank] at h₁
  rw [← s _ k.2, ← s _ i.2]; simp only [← share_amb_eq_share_const] at h₃
  have r := h.valid.rank_pos
  have := le_of_mul_le_mul_left (c := e) (h₁.trans (h₂.trans (by nlinarith))) (mul_pos p r)
  linarith

end Heights.Huge.Multiplier
end RankTwoForms
