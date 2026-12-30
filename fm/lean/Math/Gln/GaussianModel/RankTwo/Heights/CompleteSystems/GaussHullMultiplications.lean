import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.SystemModule

noncomputable section
namespace RankTwoForms.Heights.Complete.Frame
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} {X Z N T : Frame K P} {F F' V : Space K P} {U U' Y Y' J R : K.Mod Unit}
  {k l l' l'' t t' s s' η η' Λ ε : ℝ}

variable (𝓢) in
structure Carries (X Z : Frame K P) (F : Space K P) (U : K.Mod Unit) (l l' t s η : ℝ) : Prop where
  valid : X.Valid
  κ_pos : 0 < Z.κ
  factor : F.Valid
  disjoint : Disjoint F.sites X.sites
  eq : Z.toSpace = F * X.toSpace
  le : U ≤ F.lat
  lies : Lies F.sites U
  share : ∀ J ≤ X.lat, Lies F.sitesᶜ J → Z.share 𝓢.g (fun _ => l') (U * J) ≤ X.share 𝓢.g (fun _ => l) J + η
  hull : ∀ J ≤ X.lat, Lies F.sitesᶜ J → ∀ Λ ≥ 0, t * X.hull 𝓢 l (s * Λ) J ≤ Z.hull 𝓢 l' Λ (U * J) + Λ * η

theorem mul_le_lat' (f : F.Valid) (x : X.Valid) (d : Disjoint F.sites X.sites) (i : U ≤ F.lat) (j : J ≤ X.lat) (u : Lies F.sites U) (o : Lies F.sitesᶜ J) :
    U * J ≤ (F * X.toSpace).lat := by have := f.lies; have := x.lies; rw [Space.lat_mul f x.1 d]; gcongr

theorem Keeps.carries (h : T.Keeps X 𝓢.g (fun _ => l) (1 - s) η) (x : X.Valid) (t : T.Valid) (d : Disjoint X.sites T.sites) (o : s ∈ Set.Icc 0 1) :
    X.Carries 𝓢 (X.toSpace • T) T.toSpace T.lat l l (1 - s) s (max η 0) := by
  refine ⟨x, t.κ_pos, t.1, d.symm, mul_comm .., le_rfl, t.lies, fun J i j => ?_, fun Y i y Λ p => ?_⟩ <;> rw [mul_comm T.lat]
  · rw [toSpace_smul, Space.share_mul_right x.1 t.1 d _ _ j]; simp
  have n := t.smul x.1 d; have eq := lat_smul x.1 t d; have s0 := o.1; have := x.lies; have := t.lies
  have le : Y * T.lat ≤ (X.toSpace • T).lat := by rw [eq]; gcongr
  refine sub_le_iff_le_add.1 (n.le_hull 𝓢 fun J' j w => ?_)
  have top : twist (max l 0) (X.toSpace • T).lat ≤ _ := twist_le _ (le_max_right ..)
  obtain ⟨J, a, b, -, sh, ln⟩ := h d Y i y (J' ⊔ twist (max l 0) (X.toSpace • T).lat) ((sup_le (j.trans le) top).trans eq.le) (by rw [← eq]; within)
  rw [Space.share.eq_1 (X.toSpace • T).toSpace, 𝓢.g.lenShare_sup_of_le fun _ => twist_le_vanish (le_max_left ..), ← Space.share] at sh
  linarith [mul_le_mul_of_nonneg_left (x.hull_le 𝓢 l (s * Λ) Y J) (sub_nonneg.2 o.2), mul_le_mul_of_nonneg_left sh p, mul_le_mul_of_nonneg_left (le_max_left η 0) p,
    n.len_nonneg (J * T.lat) (J' ⊔ twist (max l 0) (X.toSpace • T).lat), n.len_mono le_rfl (le_sup_left (b := twist (max l 0) (X.toSpace • T).lat)) w,
    mul_nonneg (by positivity : 0 ≤ s * s * Λ) (x.share_nonneg 𝓢.g (fun _ => l) J)]

theorem share_mul_le (x : X.Valid) (f : F.Valid) (d : Disjoint F.sites X.sites) (i : U ≤ F.lat) (j : J ≤ X.lat) (u : Lies F.sites U) (o : Lies F.sitesᶜ J)
    (v : Weight P) (m m' : P → ℝ) (b : Bdd m := by fun_prop) (b' : Bdd m' := by fun_prop) :
    (F • X).share v (fun z => m z + m' z) (U * J) ≤ F.share v m U + X.share v m' J := by
  have := x.lies; have := f.lies; have := bdd_len U (F.vanish m)
  have h := v.lenShare_smul_vanish_le (S := F.sitesᶜ) (A' := F.kernel) (fun z => On.compl (x.kernel_on z) d) (by simpa using f.kernel_on) (.of_le i) (.of_le j) m' m
  have first : (v fun z => ValuedField.len U (F.vanish m z) * exc (span J) (X.kernel z)) ≤ v fun z => ValuedField.len U (F.vanish m z) * X.rank :=
    v.mono fun z => mul_le_mul_of_nonneg_left (by rw [← x.rank_eq z]; gcongr; exact (span.mono j).trans (span_lat _).le) (ValuedField.len_nonneg ..)
  simp only [span_lat, f.rank_eq, Weight.mul_const, ← Weight.lenShare_def, pow_unit, sup_comm (X.kernel _), add_comm (m' _)] at h first
  rw [x.lenShare_eq] at h; rw [f.lenShare_eq] at first
  rw [Space.share, div_le_iff₀ (x.smul f d).rank_pos, Space.vanish, lat_smul f x d]
  exact h.trans (by simp only [toSpace_smul, Space.mul_rank]; linarith)

theorem carries_smul (x : X.Valid) (f : F.Valid) (d : Disjoint F.sites X.sites) (i : U ≤ F.lat) (u : Lies F.sites U) (p : 0 ≤ l)
    (lo : F.share 𝓢.g (fun _ => k) U ≤ η) (hi : l - η ≤ F.share 𝓢.g (fun _ => k + l) U) : X.Carries 𝓢 (F • X) F U l (k + l) 1 1 (2 * η) := by
  have n := x.smul f d; have := x.lies; have := f.lies; have r := x.rank_pos; have r' := f.rank_pos; have κ := x.κ_pos; have := x.hasLim
  have a (z) : On F.sitesᶜ (X.kernel z) := On.compl (x.kernel_on z) d
  have a' (z) : On F.sitesᶜᶜ (F.kernel z) := by simpa using f.kernel_on z
  have eq : (ValuedField.vanish (F.lat • X.lat) (fun z => X.kernel z ⊔ (F.kernel z).pow Unit) fun _ => l + k) = (F • X).vanish fun _ => k + l := by
    rw [Space.vanish, lat_smul f x d, add_comm]; simp only [pow_unit, sup_comm (X.kernel _)]; rfl
  have η0 := (f.share_nonneg 𝓢.g (fun _ => k) U).trans lo
  have b := bdd_len U (F.vanish fun _ => k)
  refine ⟨x, κ, f, d, rfl, i, u, fun J j o => ?_, fun J j o Λ q => ?_⟩
  · linarith [share_mul_le x f d i j u o 𝓢.g (fun _ => k) fun _ => l]
  have h := 𝓢.g.mul_lenHull_le_smul a a' F.rank (Λ * X.κ) j (.of_le i) (fun _ => l) fun _ => k
  have b' := bdd_len U (F.vanish fun _ => k + l); have b'' := bdd_len_twist F.lat U F.kernel (fun _ => l) fun _ => k
  have rest : (𝓢.g fun z => ValuedField.len (twist k F.lat) (U ⊔ F.vanish (fun _ => l + k) z) + ValuedField.len U (F.vanish (fun _ => k + l) z)) ≤
      𝓢.g fun z => ValuedField.len U (F.vanish (fun _ => k) z) + l * F.rank := 𝓢.g.mono fun z => by
    simp only [Space.vanish, vanish_apply]
    rw [add_comm k, ← len_sup_eq .., sup_comm (twist k _), len_sup_eq ..]
    refine add_le_add (len_mono_right _ (sup_le_sup_left le_sup_right _)) ?_
    rw [← twist_twist, len_target _ _ p, span_twist, span_lat, f.rank_eq]
  simp only [span_lat, f.rank_eq, x.rank_eq, sub_self, posPart_zero, zero_mul, Weight.const, mul_zero, zero_add, Weight.mul_const] at h
  rw [Weight.map_add, Weight.map_add, ← Weight.lenShare_def _ (F.vanish _), ← Weight.lenShare_def _ (F.vanish _), f.lenShare_eq, f.lenShare_eq] at rest
  rw [one_mul, one_mul, hull, hull, ← sub_le_iff_le_add, le_div_iff₀ n.unit_pos, ← eq]
  refine le_trans ?_ (sub_le_iff_le_add.2 h)
  grw [(by simp only [Weight.const, Weight.IsMean.mass_eq, one_mul] at rest; nlinarith :
    (𝓢.g fun z => ValuedField.len (twist k F.lat) (U ⊔ F.vanish (fun _ => l + k) z)) ≤ 2 * η * F.rank)]
  apply le_of_eq; simp only [κ_smul, toSpace_smul, Space.mul_rank]; field_simp

namespace Carries
variable (c : X.Carries 𝓢 Z F U l l' t s η)
include c

theorem valid' : Z.Valid := ⟨c.eq ▸ c.factor.mul c.valid.1 c.disjoint, c.κ_pos⟩

theorem sites_eq : Z.sites = F.sites ∪ X.sites := congrArg Space.sites c.eq

theorem mul_le (j : J ≤ X.lat) (o : Lies F.sitesᶜ J := by sites) : U * J ≤ Z.lat := c.eq ▸ mul_le_lat' c.factor c.valid c.disjoint c.le j c.lies o

theorem nonneg : 0 ≤ η := by simpa [Space.share] using c.share ⊥ bot_le (Class.bot _)

protected theorem mono (o : t' ∈ Set.Icc 0 t) (o' : s' ∈ Set.Icc 0 s) (le : η ≤ η') : X.Carries 𝓢 Z F U l l' t' s' η' :=
  { c with
    share := fun J j k => by linarith [c.share J j k]
    hull := fun J j k Λ p => by
      have := mul_le_mul o.2 (c.valid.hull_le_of_le 𝓢 l (mul_le_mul_of_nonneg_right o'.2 p) (le_refl J) (p := mul_nonneg o'.1 p))
        (c.valid.hull_nonneg 𝓢 l _ J (p := mul_nonneg o'.1 p)) (o.1.trans o.2)
      linarith [c.hull J j k Λ p, mul_le_mul_of_nonneg_left le p] }

protected theorem trans (c' : Z.Carries 𝓢 N F' U' l' l'' t' s' η') (o : t' ∈ Set.Icc 0 1) (o' : s' ∈ Set.Icc 0 1) :
    X.Carries 𝓢 N (F' * F) (U' * U) l l'' (t' * t) (s * s') (η + η') := by
  have ⟨d, d'⟩ := Set.disjoint_union_right.1 (c.sites_eq ▸ c'.disjoint); have := c.lies
  refine ⟨c.valid, c'.κ_pos, c'.factor.mul c.factor d, d'.union_left c.disjoint, by rw [c'.eq, c.eq, mul_assoc],
    Space.mul_le_lat c'.factor c.factor d c'.le c.le c'.lies c.lies, Lies.mul (Lies.inl c'.lies) (Lies.inr c.lies),
    fun J j (k : Lies (F'.sites ∪ F.sites)ᶜ J) => ?_, fun J j (k : Lies (F'.sites ∪ F.sites)ᶜ J) Λ p => ?_⟩ <;> simp only [mul_assoc]
  · linarith [c.share J j (by sites), c'.share _ (c.mul_le j) (by sites)]
  · linarith [mul_le_mul_of_nonneg_left (c.hull J j (by sites) _ (mul_nonneg o'.1 p)) o.1, c'.hull _ (c.mul_le j) (by sites) Λ p,
      mul_le_of_le_one_left (mul_nonneg p c.nonneg) ((mul_le_of_le_one_left o'.1 o.2).trans o'.2)]

theorem le_len (j : J ≤ X.lat) (o : Lies F.sitesᶜ J) (R) (Λ : ℝ) (w : U * J ≲ R := by within) (v : R ≲ Z.lat := by within) (p : 0 ≤ Λ := by positivity) :
    t * X.hull 𝓢 l (s * Λ) J ≤ Z.len (U * J) R + Λ * (Z.share 𝓢.g (fun _ => l') R + η) := by
  linarith [c.hull J j o Λ p, c.valid'.hull_le 𝓢 l' Λ _ R w]

theorem hall (i : Y ≤ X.lat) (j : J ≤ Y) (u : Y ≲ J) (o : Lies F.sitesᶜ J) (m : t ∈ Set.Icc 0 1) (q : 0 ≤ s) (R) (Λ : ℝ) (w : U * J ≲ R := by within)
    (v : R ≲ Z.lat := by within) (p : 0 ≤ Λ := by positivity) :
    t * X.hull 𝓢 l (s * Λ) Y ≤ X.len Y J + Z.len (U * J) R + Λ * (Z.share 𝓢.g (fun _ => l') R + η) := by
  linarith [c.le_len (j.trans i) o R Λ w, mul_le_mul_of_nonneg_left (c.valid.hull_le_hull 𝓢 l (le_refl (s * Λ)) Y J) m.1, mul_le_of_le_one_left (c.valid.len_nonneg Y J) m.2]

end Carries
end RankTwoForms.Heights.Complete.Frame
