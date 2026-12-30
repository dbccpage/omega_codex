import Gln.GaussianModel.RankTwo.Descent.Modules.Defs
import Gln.GaussianModel.RankTwo.Descent.Modules.Basic

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {I : Type} {l : Filter I} {L : I → Lin}
  [∀ i, Sited (L i)] {P : I → Type} {w : ∀ i, Weight (P i)} {ι κ : Type} [Finite ι] [Finite κ] {T : Set Site} {δ δ' : ℝ}
set_option linter.unusedSectionVars false

namespace AtMost
variable {u v : I → ℝ}

theorem _root_.Filter.Tendsto.atMost (h : Tendsto u l (𝓝 δ)) : AtMost l u δ := fun _ e => h.eventually_le_const (by simpa)

theorem mono (h : AtMost l u δ) (le : ∀ i, v i ≤ u i) (e : δ ≤ δ' := by simp) : AtMost l v δ' := fun ε p => (h ε p).mono fun i _ => by linarith [le i]

theorem tendsto (h : AtMost l u δ) : Tendsto (fun i => max (u i) δ) l (𝓝 δ) :=
  tendsto_order.2 ⟨fun _ e => .of_forall fun _ => lt_max_of_lt_right e, fun c e => (h ((c - δ) / 2) (by simpa)).mono fun _ _ => max_lt (by linarith) e⟩

theorem add (h : AtMost l u δ) (h' : AtMost l v δ') : AtMost l (fun i => u i + v i) (δ + δ') :=
  (h.tendsto.add h'.tendsto).atMost.mono fun _ => add_le_add (le_max_left ..) (le_max_left ..)

theorem mul (h : AtMost l u δ) (h' : Tendsto v l (𝓝 δ')) (p : ∀ i, 0 ≤ v i) : AtMost l (fun i => u i * v i) (δ * δ') :=
  (h.tendsto.mul h').atMost.mono fun i => mul_le_mul_of_nonneg_right (le_max_left ..) (p i)

theorem mul_const (h : AtMost l u δ) (p : 0 ≤ δ') : AtMost l (fun i => u i * δ') (δ * δ') := h.mul tendsto_const_nhds fun _ => p

theorem le [l.NeBot] (h : AtMost l u δ) (le : ∀ i, δ' ≤ u i) : δ' ≤ δ := ge_of_tendsto' h.tendsto fun i => le_max_of_le_left (le i)

end AtMost

namespace Target
variable (τ : Target L P T) {a b c : ∀ x : Σ i, P i, (L x.1).Sub ι} {i : I} {Z Z' X : (L i).Sub ι}

theorem share_nonneg : 0 ≤ τ.share w a i Z := div_nonneg ((w i).nonneg (by simp)) (τ.pos i).le

theorem share_le {b : ∀ x : Σ i, P i, (L x.1).Sub κ} {Z'} (h : ∀ z, exc Z ((τ.ker i z).pow ι ⊔ a ⟨i, z⟩) ≤ exc Z' ((τ.ker i z).pow κ ⊔ b ⟨i, z⟩)) :
    τ.share w a i Z ≤ τ.share w b i Z' := div_le_div_of_nonneg_right ((w i).mono h) (τ.pos i).le

@[gcongr] theorem share_mono (h : Z ≤ Z') : τ.share w a i Z ≤ τ.share w a i Z' := τ.share_le fun _ => excess_mono₃ h le_rfl

theorem share_le_add (h : ∀ z, exc X ((τ.ker i z).pow ι ⊔ c ⟨i, z⟩) ≤ exc Z ((τ.ker i z).pow ι ⊔ a ⟨i, z⟩) + exc Z' ((τ.ker i z).pow ι ⊔ b ⟨i, z⟩)) :
    τ.share w c i X ≤ τ.share w a i Z + τ.share w b i Z' := by
  simpa [share, add_div] using div_le_div_of_nonneg_right ((w i).mono h) (τ.pos i).le

theorem excess_ker_pow_sup_le {A B : (L i).Sub ι} (le : Z ≤ (τ.N i).pow ι) (a : On Tᶜ A) (b : On Tᶜ B) (z) :
    exc Z ((τ.ker i z).pow ι ⊔ B) ≤ exc Z ((τ.ker i z).pow ι ⊔ A) + τ.r i * exc A B := by
  have := exc_nonneg A B
  grw [← τ.rank i z]
  exact (τ.flat_ker i z).excess_pow_sup_le_of_flat (τ.flat i) (τ.le i z) (τ.on_ker i z) (τ.on i) a b le

theorem excess_inf_relImage_le {R : (L i).Sub (ι ⊕ κ)} {A B} (r : On Tᶜ R) (a : On Tᶜ A) (b : On Tᶜ B) (Z z) :
    exc ((τ.N i).pow κ ⊓ R.relImage Z) ((τ.ker i z).pow κ ⊔ B) ≤ exc Z ((τ.ker i z).pow ι ⊔ A) + τ.r i * exc (R.relImage A) B := by
  have o := τ.on_ker i z
  have := (τ.flat_ker i z).relImage_sup_le (X := A) (R := R) (by sites) (by sites)
  grw [τ.excess_ker_pow_sup_le inf_le_left (Class.relImage _ r a) b, ← this, excess_mono₃ inf_le_right le_rfl, exc_relImage_le₂ R R, excess_self₃, zero_add]

theorem share_le_of {c : ℝ} {e : P i → ℝ} (d : Bdd e)
    (h : ∀ z, exc Z ((τ.ker i z).pow ι ⊔ b ⟨i, z⟩) ≤ exc Z ((τ.ker i z).pow ι ⊔ a ⟨i, z⟩) * c + τ.r i * e z) :
    τ.share w b i Z ≤ τ.share w a i Z * c + w i e := by
  simpa [share, add_div, (τ.pos i).ne', div_mul_eq_mul_div] using div_le_div_of_nonneg_right ((w i).mono h) (τ.pos i).le

theorem share_le_share_add_rankModulo (le : Z ≤ (τ.N i).pow ι) (o : ∀ x, On Tᶜ (a x)) (o' : ∀ x, On Tᶜ (b x)) :
    τ.share w b i Z ≤ τ.share w a i Z + w i fun z => exc (a ⟨i, z⟩) (b ⟨i, z⟩) :=
  mul_one (τ.share w a i Z) ▸ τ.share_le_of (Bdd.exc (L := L i) _ _) fun z => by simpa using τ.excess_ker_pow_sup_le le (o ⟨i, z⟩) (o' ⟨i, z⟩) z

end Target

namespace Stages
variable [∀ i, (w i).IsMean] {𝒮 : Stages S f l L w} {τ : Target L P T}

theorem exists_value {A : Ω.Sub ι} (𝒮 : Stages S f l L w) (τ : Target L P T) (o : On Tᶜ A) : ∃ a, 𝒮.value.Rep A a ∧ ∀ x, On Tᶜ (a x) :=
  let ⟨a, _, h, _, d, o⟩ := 𝒮.value.exists_off τ.countable o; ⟨a, h, fun x => On.compl (o x) d⟩

namespace Takes
variable {J J' : k.Sub ι} {A B : Ω.Sub ι}

theorem intro {Z a} (o : On Tᶜ A) (z : 𝒮.const.Rep J Z) (le : ∀ i, Z i ≤ (τ.N i).pow ι) (v : 𝒮.value.Rep A a) (o' : ∀ x, On Tᶜ (a x))
    (h : AtMost l (fun i => τ.share w a i (Z i)) δ) : 𝒮.Takes τ J A δ :=
  ⟨o, Z, z, le, fun _ v' b => (h.add (𝒮.value.tendsto_mean_excess v v').atMost).mono
    fun i => τ.share_le_share_add_rankModulo (le i) o' b⟩

theorem mono (h : 𝒮.Takes τ J A δ) (le : J' ≤ J) (o : On Tᶜ B) (e : δ + exc A B ≤ δ') : 𝒮.Takes τ J' B δ' := by
  obtain ⟨⟨Z, z, n, s⟩, ⟨j, -, r⟩, ⟨a, v, oa⟩, b, v', ob⟩ :=
    And.intro h.out (And.intro (𝒮.const.exists_rep J') (And.intro (𝒮.exists_value τ h.off) (𝒮.exists_value τ o)))
  exact intro o (inf_of_le_right le ▸ 𝒮.const.inf z r) (fun i => inf_le_of_left_le (n i)) v' ob
    (((s a v oa).add (𝒮.value.tendsto_mean_excess v v').atMost).mono (fun i => (τ.share_mono inf_le_left).trans (τ.share_le_share_add_rankModulo (n i) oa ob)) e)

theorem sup (h : 𝒮.Takes τ J A δ) (h' : 𝒮.Takes τ J' A δ') : 𝒮.Takes τ (J ⊔ J') A (δ + δ') :=
  let ⟨o, _, z, n, s⟩ := h; let ⟨_, _, z', n', s'⟩ := h'
  ⟨o, _, 𝒮.const.sup z z', fun i => sup_le (n i) (n' i), fun a v o => ((s a v o).add (s' a v o)).mono fun _ => τ.share_le_add fun _ => excess_sup_le₂ ..⟩

theorem inf (h : 𝒮.Takes τ J A δ) (h' : 𝒮.Takes τ J B δ') : 𝒮.Takes τ J (A ⊓ B) (δ + δ') := by
  obtain ⟨⟨Z, z, n, s⟩, ⟨Z', z', -, s'⟩, ⟨a, v, oa⟩, b, v', ob⟩ :=
    And.intro h.out (And.intro h'.out (And.intro (𝒮.exists_value τ h.off) (𝒮.exists_value τ h'.off)))
  refine intro (Class.inf _ h.off h'.off) (inf_idem J ▸ 𝒮.const.inf z z') (fun i => inf_le_of_left_le (n i)) (𝒮.value.inf v v')
    (fun x => Class.inf _ (oa x) (ob x)) (((s a v oa).add (s' b v' ob)).mono fun i => τ.share_le_add fun z => ?_)
  rw [(τ.flat_ker i z).sup_inf (On.indep_compl (τ.on_ker i z) (oa ⟨i, z⟩)).symm (On.indep_compl (τ.on_ker i z) (ob ⟨i, z⟩)).symm]
  exact excess_inf_inf ..

theorem map (h : 𝒮.Takes τ J A δ) (m : Mat ι κ) : 𝒮.Takes τ (J.map m) (A.map m) δ := by
  obtain ⟨⟨Z, z, n, s⟩, a, v, o⟩ := And.intro h.out (𝒮.exists_value τ h.off)
  refine intro (Class.map _ h.off) (𝒮.const.map m z) (fun i => map_le_iff.2 ((n i).trans (pow_le_comap _ m))) (𝒮.value.map m v)
    (fun x => Class.map _ (o x)) ((s a v o).mono fun i => τ.share_le fun z => (excess_mono₃ le_rfl ?_).trans (excess_map_le₃ m ..))
  rw [Lin.Sub.map_sup]; exact sup_le_sup_right (map_le_iff.2 (pow_le_comap _ m)) _

variable {W : k.Sub Unit} {x : ∀ i, (L i).Sub Unit}

theorem comap (h : 𝒮.Takes τ J A δ) (m : Mat κ ι) (r : 𝒮.const.Rep W x) (le : ∀ i, x i ≤ τ.N i) : 𝒮.Takes τ (W.pow κ ⊓ J.comap m) (A.comap m) δ := by
  obtain ⟨⟨Z, z, -, s⟩, a, v, o⟩ := And.intro h.out (𝒮.exists_value τ h.off)
  refine intro (Class.comap _ h.off) (𝒮.const.inf (𝒮.const.pow κ r) (𝒮.const.comap m z)) (fun i => inf_le_of_left_le (Lin.Sub.pow_mono (le i)))
    (𝒮.value.comap m v) (fun x => Class.comap _ (o x)) ((s a v o).mono fun i => τ.share_le fun z => (excess_mono₃ inf_le_right ?_).trans (excess_comap_le₄ m ..))
  rw [(τ.flat_ker i z).comap_sup (On.indep_compl (τ.on_ker i z) (o ⟨i, z⟩)).symm]

theorem const {C : S.const.lin.Sub ι} (o : On Tᶜ C) (r : 𝒮.const.Rep W x) (le : ∀ i, x i ≤ τ.N i) : 𝒮.Takes τ (W.pow ι ⊓ f C) (S.const.incl C) 0 := by
  obtain ⟨c, R, v, -, d, oc⟩ := 𝒮.const.exists_off τ.countable (f.on o)
  refine intro (S.const.incl.on o) (𝒮.const.inf (𝒮.const.pow ι r) v) (fun i => inf_le_of_left_le (Lin.Sub.pow_mono (le i))) (𝒮.value_const v)
    (fun x => On.compl (oc _) d) (tendsto_const_nhds.atMost.mono (fun i => ?_) le_rfl)
  have e (X Y : (L i).Sub ι) : exc (X ⊓ c i) (Y ⊔ c i) = 0 := excess_eq_zero₂.2 (by order)
  simp [Target.share, e]

theorem nonneg [l.NeBot] (h : 𝒮.Takes τ J A δ) : 0 ≤ δ :=
  let ⟨_, _, _, s⟩ := h.out; let ⟨a, v, o⟩ := 𝒮.exists_value τ h.off; (s a v o).le fun _ => τ.share_nonneg

theorem _root_.RankTwoForms.Descent.Target.share_perm (τ : Target L P T) {g : Equiv.Perm Site} (e : ∀ s ∈ T, g s = s) (a : ∀ x : Σ i, P i, (L x.1).Sub ι) (i Z) :
    τ.share w (fun x => GaussianFoundations.perm g (a x)) i (GaussianFoundations.perm g Z) = τ.share w a i Z := by
  refine congrArg (· / _) ((w i).congr fun z => ?_)
  rw [← (GaussianFoundations.perm g).excess_hom_eq Z, Hom.map_sup, Lax.map_pow, On.fixed (τ.on_ker i z) e]

theorem perm (h : 𝒮.Takes τ J A δ) {g : Equiv.Perm Site} (e : ∀ s ∈ T, g s = s) : 𝒮.Takes τ (GaussianFoundations.perm g J) (GaussianFoundations.perm g A) δ := by
  obtain ⟨⟨Z, z, n, s⟩, a, v, o⟩ := And.intro h.out (𝒮.exists_value τ h.off)
  have c : g '' Tᶜ = Tᶜ := by rw [Set.image_compl_eq g.bijective, Site.image_of_fix e]
  exact intro (c ▸ On.image h.off g) (𝒮.const.perm g z) (fun i => by simpa [On.fixed (τ.on i) e] using (GaussianFoundations.perm g).mono (n i)) (𝒮.value.perm g v)
    (fun x => c ▸ On.image (o x) g) (by simpa only [τ.share_perm e] using s a v o)

theorem mul {J : k.Sub Unit} {A B} {R : Set Site} (h : 𝒮.Takes τ J A δ) (sub : T ⊆ R) (oj : On R J) (oa : On R A) (ob : On Rᶜ B) :
    𝒮.Takes τ J (A ⊔ B) (δ * (1 - rk B)) := by
  obtain ⟨⟨off, Z, z, n, s⟩, R', d, c, ob⟩ := And.intro h (On.exists_countable ob)
  obtain ⟨j, R₁, r, c₁, d₁, o₁⟩ := 𝒮.const.exists_off (X := J) c (by sites)
  obtain ⟨a, R₂, v, c₂, d₂, o₂⟩ := 𝒮.value.exists_off (X := A) (τ.countable.union c) (by sites)
  have c' := τ.countable.union (c₁.union c₂)
  obtain ⟨b, R₃, v', q, c₃, d₃, o₃⟩ := 𝒮.value.exists_flat_off (X := B) c' (by sites)
  choose g Q e _ _ d₄ o₄ using fun i => exists_perm_fresh c' c₃ (Z i)
  have e' i s (m : s ∈ T) := e i s (.inl m)
  have t := tendsto_mean ((𝒮.value.rk v').sub_const (rk B)).abs (.abs (.sub (bdd_rk b) (.const _)))
  refine intro (Z := fun i => GaussianFoundations.perm (g i) (Z i)) (by sites) (𝒮.const.congr r ?_)
    (fun i => by simpa [On.fixed (τ.on i) (e' i)] using (GaussianFoundations.perm (g i)).mono (n i)) (𝒮.value.sup v v') (fun x => by sites [o₂ x, o₃ x])
    ((((s a v fun x => by sites [o₂ x]).mul_const (sub_nonneg.2 (rk_le_one B))).add t.atMost).mono fun i => ?_)
  · refine (dist_self J ▸ 𝒮.const.dist r z).congr fun i => ?_
    rw [← (GaussianFoundations.perm (g i)).dist_eq, On.fixed (On.inr (On.inl (o₁ i))) (e i)]
  · rw [← τ.share_perm (e' i) a]
    simp only [On.fixed (On.inr (On.inr (o₂ _))) (e i)]
    refine τ.share_le_of ((Bdd.rk (L := L i) _).sub (.const _)).abs fun z => ?_
    have u := τ.excess_ker_pow_sup_le (i := i) (Z := GaussianFoundations.perm (g i) (Z i)) (B := a ⟨i, z⟩) (by simpa [On.fixed (τ.on i) (e' i)] using (GaussianFoundations.perm (g i)).mono (n i))
      (Class.top _) (by sites [o₂ ⟨i, z⟩]) z
    have m := (q ⟨i, z⟩).excess_pow_sup (X := GaussianFoundations.perm (g i) (Z i)) (Y := τ.ker i z ⊔ a ⟨i, z⟩) (by sites [o₃ ⟨i, z⟩, o₄ i, d₄ i])
      (by sites [o₃ ⟨i, z⟩, o₂ ⟨i, z⟩, τ.on_ker i z])
    rw [sup_top_eq, excess_eq_zero₂.2 le_top, zero_add] at u
    replace u := u.trans (mul_le_of_le_one_right (τ.pos i).le ((excess_le_rk₂ ..).trans (rk_le_one _)))
    simp only [pow_unit] at u m ⊢
    rw [← sup_assoc, sup_comm _ (b ⟨i, z⟩), m]
    nlinarith [neg_le_abs (rk (b ⟨i, z⟩) - rk B), abs_nonneg (rk (b ⟨i, z⟩) - rk B), exc_nonneg (GaussianFoundations.perm (g i) (Z i)) (τ.ker i z ⊔ a ⟨i, z⟩)]

end Takes

variable (𝒮 τ) in
structure Presents (Y : Presented k S) : Prop where
  sites : Y.sites = T
  source : ∃ x, 𝒮.const.Rep Y.source x ∧ ∀ i, x i ≤ τ.N i
  rel (n) : Y.rel n ≤ Y.source ∧ 𝒮.Takes τ (Y.rel n) (Y.kernel n) (Y.err n)

@[simps] def Presents.meaning [l.NeBot] {Y : Presented k S} (p : 𝒮.Presents τ Y) : Y.Meaning f where
  Takes {ι} _ J A δ := J ≤ Y.source.pow ι ∧ 𝒮.Takes τ J A δ
  off t := p.sites ▸ t.2.off
  le t := t.1
  nonneg t := t.2.nonneg
  rel n := by simpa using p.rel n
  const o := let ⟨_, r, le⟩ := p.source; ⟨inf_le_left, .const (p.sites ▸ o) r le⟩
  mono t le o e := ⟨le.trans t.1, t.2.mono le (p.sites ▸ o) e⟩
  sup t t' := ⟨sup_le t.1 t'.1, t.2.sup t'.2⟩
  inf t t' := ⟨t.1, t.2.inf t'.2⟩
  map m _ _ _ t := ⟨map_le_iff.2 (t.1.trans (pow_le_comap _ m)), t.2.map m⟩
  comap m _ _ _ t := let ⟨_, r, le⟩ := p.source; ⟨inf_le_left, t.2.comap m r le⟩
  perm {_ _ _ _ _ g} t e := ⟨by simpa [On.fixed Y.on_source e] using (perm g).mono t.1, t.2.perm (p.sites ▸ e)⟩
  mul t s j a b := ⟨t.1, t.2.mul (p.sites ▸ s) j a b⟩

end Stages
end RankTwoForms.Descent
