import Gln.GaussianModel.SteinbergForms.Legs.FarPoints.CoordinateTypes
import Gln.GaussianModel.SteinbergForms.Legs.ReciprocityLaw.CongruenceMonotonicity
import Gln.GaussianModel.SteinbergForms.Legs.ReciprocityLaw.LimitsAtCMPoints
import Gln.GaussianModel.SteinbergForms.Legs.Points.HeightsAndCongruences
import Gln.GaussianModel.SteinbergForms.Legs.Points.Basic

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology CM
open GaussianFoundations.Ideles (Idele pnorm primeClass primeIdele inorm)
open Maass.Legs (Cl fine)
open SteinbergForms.Theta (Config Family)
open SteinbergRankThree (Origin)

theorem inorm_eq_exp {K : Type} [Field K] [NumberField K] (u : Idele K) : inorm u = Real.exp (-Ideles.pos (u : Cl K)) := by
  rw [Ideles.pos_mk, neg_neg, Real.exp_log (Ideles.inorm_pos u)]

theorem Precedes.translate {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α : Type} [Finite α] {I : Type} {x : GalQ → ℝ → Config L α} {x'} {R : _ → I → Prop}
    (h : Precedes W x x' R) (s : ℝ) : Precedes W (fun γ t => x γ (s + t)) (fun i γ t => x' i γ (s + t)) R :=
  Reduces.mono h (fun b : _ × _ => (b.1, s + b.2)) (fun b : _ × _ × _ => (b.1, b.2.1, s + b.2.2)) s.exp_pos (fun _ => Real.exp_add ..) (by
    simp +contextual [Real.exp_add])

variable [Datum] {O : Origin} {s s' : Set Abelian.Col} {g : (Full D)ˣ} {B : GL (Fin n) Qbar} {ε : ℝ}

variable (O s g B) in
def point (l : CM.Label) : Family O.L D := family O.W s (g * l.1) B 1 l.2

variable (s B) in
abbrev IsKind : Prop := s = ∅ ∨ s = {column} ∧ B = 1

variable [Claims O.W]

theorem allPoints (k : IsKind s B) (f : g ∈ fits s) (t₀ : ℝ) : AllPoints O fun γ t => family O.W s g B γ (t₀ + t) := fun a w => by
  simpa only [mul_one] using! (Claims.isPoint (W := O.W) a w k f).translate 1 t₀

variable (O s) in
structure IsCM (x : CM.Special) (i : x.K →+* Qbar) : Prop where
  kind : IsKind s x.frame
  mem (u) : x.idele u ∈ fits s
  diag {w g} : 0 < w → g ∈ fits s → ∀ a γ t, (family O.W s (x.idele (Ideles.diag a) * g) x.frame γ t w).Equiv (family O.W s g x.frame γ t w)
  precedes {α : Type} [Finite α] {w} (a : α → D × ℝ) {g} : 0 < w → g ∈ fits s → 1 ≤ modulus g →
    Precedes O.W (conf O.W w a s g x.frame) (fun 𝔭 => conf O.W w a s ((x.idele (primeIdele 𝔭))⁻¹ * g) x.frame) fun P 𝔭 => P.under i = 𝔭 ∧ pnorm 𝔭 = P.p

theorem isCM_std : IsCM O {column} .std (Abelian.type {column} column) :=
  ⟨.inr ⟨rfl, rfl⟩, Special.idele_mem_fits _, fun w => family_diag_mixed O.W w, fun a _ w f _ => Claims.mixed a w f⟩

theorem isCM_special_emb (x : CM.Special) : IsCM O ∅ x x.emb := ⟨.inl rfl, by simp, fun w _ a => family_diag O.W w x a _, fun a g w _ l => by
  simpa [Function.comp_def] using! (Claims.sharp (W := O.W) a x g w).mono (fun b : GalQ × ℝ => (⟨1, by simpa⟩, b))
    (fun b : _ × GalQ × ℝ => ((primeIdele b.1)⁻¹, b.2)) one_pos (size' := (Real.exp ·.2))
    (R' := fun b b' P s => b'.2 = b ∧ s = Real.exp b.2 ∧ (b.1⁻¹ • P).under x.emb = b'.1 ∧ pnorm b'.1 = P.p) (by simp) (by simp +contextual)⟩

omit [Claims O.W] in
theorem IsCM.equiv {x i} (h : IsCM O s x i) {w} (p : 0 < w) (f : g ∈ fits s) (u : Idele x.K) (γ t) :
    (family O.W s ((x.idele (u : Cl x.K).out)⁻¹ * g) x.frame γ t w).Equiv (family O.W s ((x.idele u)⁻¹ * g) x.frame γ t w) := by
  obtain ⟨⟨_, a, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (NumberField.IdeleGroup.principalSubgroup _ x.K) u
  convert h.diag p (mul_mem (inv_mem (h.mem u)) f) a⁻¹ γ t using 2
  rw [e, map_mul, mul_inv_rev, mul_assoc, map_inv, map_inv]

variable [Sheaves O.L] [Places O.L] {C : TrueCover O} (T : C.Test)

omit [Claims O.W] in
theorem countAt_le {x y : CM.Label → Family O.L D} (h : ∀ b, (T.part x b).Below (T.part y b) ε) (z) : T.countAt x z ≤ T.countAt y z + T.n * ε := by
  simpa only [Theta.Test.countAt, T.config_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using (Config.Below.tensor h).comap _ _

omit [Claims O.W] in
theorem countAt_congr {x y : CM.Label → Family O.L D} (h : ∀ b, (x (T.label b) (T.degree b)).Equiv (y (T.label b) (T.degree b))) (z) :
    T.countAt x z = T.countAt y z :=
  le_antisymm (by simpa using countAt_le T (x := x) (y := y) (fun b => (h b).below _) z) (by simpa using countAt_le T (x := y) (y := x) (fun b => (h b).symm.below _) z)

omit [Claims O.W] in
theorem countAt_near (f : ∀ b, (T.label b).1 ∈ fits s) (e : 0 < ε) :
    ∀ᶠ u in 𝓝 1, u ∈ fits s → ∀ g ∈ fits s, ∀ B z, T.countAt (point O s (g * u) B) z ≤ T.countAt (point O s g B) z + ε := by
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e T.n
  filter_upwards [eventually_all.2 fun b => ((by fun_prop : Continuous fun u => ((T.label b).1⁻¹ * u * (T.label b).1, (0 : ℝ))).tendsto' 1 (1, 0) (by simp)).eventually
    (family_near O.W (T.degree_pos b) (fun a => (T.site a, T.order a)) s p)] with u h m g k B z
  grw [countAt_le T (y := point O s g B) (ε := δ), l]
  exact fun b => by simpa [mul_assoc, Theta.Test.part, point] using h b (mul_mem (mul_mem (inv_mem (f b)) m) (f b)) _ (mul_mem k (f b)) B 1 (T.label b).2

variable (s g B) in
def testConfiguration (γ : GalQ) (t : ℝ) : Config O.L (Fin T.m) := T.config fun l => family O.W s (g * l.1) B γ (l.2 + t)

omit [Claims O.W] in
theorem testConfiguration_one : testConfiguration s g B T 1 0 = T.config (point O s g B) := by simp only [testConfiguration, add_zero]; rfl

theorem isPoint_testConfiguration (k : IsKind s B) (f : ∀ b, g * (T.label b).1 ∈ fits s) : IsPoint O.W (testConfiguration s g B T) := isPoint_test T fun b => allPoints k (f b) _

omit [Claims O.W] in
theorem precedes_testConfiguration {I : Type} {k : I → (Full D)ˣ} {B' : I → GL (Fin n) Qbar} {R} (h : ∀ b (a : Fin T.m → D × ℝ), Precedes O.W
    (conf O.W (T.degree b) a s (g * (T.label b).1) B) (fun i => conf O.W (T.degree b) a s' (k i * (g * (T.label b).1)) (B' i)) R) :
    Precedes O.W (testConfiguration s g B T) (fun i => testConfiguration s' (k i * g) (B' i) T) R := by
  unfold testConfiguration; simp only [T.config_eq, mul_assoc]
  exact (Reduces.tensor (fun b => (h b _).translate (T.label b).2) fun _ _ _ _ r => r.2.1 ▸ Real.exp_pos _).comap _

variable (s) in
def cmFun (x : CM.Special) (g : (Full D)ˣ) (T : C.Test) (y : C.Z × Cl x.K) : ℝ := T.countAt (point O s ((x.idele y.2.out)⁻¹ * g) x.frame) y.1

theorem eventually_ratio (x : CM.Special) (g) : ∀ᶠ c in fine x.K, 1 ≤ modulus ((x.idele c.out)⁻¹ * g) :=
  (((Real.tendsto_exp_atTop.comp tendsto_comap).atTop_mul_const (modulus_pos g)).eventually_ge_atTop 1).mono fun c => by
    simp [inorm_eq_exp, Real.exp_neg]

namespace IsCM
variable {x : CM.Special} {i j : x.K →+* Qbar} (h : IsCM O s x i) {T} (m : g ∈ fits s) (f : ∀ b, (T.label b).1 ∈ fits s)
include h m f

omit [Claims O.W] in
theorem cmFun_eq {z c} {u : Idele x.K} (e : (u : Cl x.K) = c) : cmFun s x g T (z, c) = T.countAt (point O s ((x.idele u)⁻¹ * g) x.frame) z := by
  subst e
  have k b := h.equiv (T.degree_pos b) (mul_mem m (f b)) u 1 (T.label b).2
  simp only [← mul_assoc] at k
  exact countAt_congr T (x := point O s _ _) (y := point O s _ _) k z

variable [C.Usual]

section
variable (h' : IsCM O s' x j) (f' : ∀ b, (T.label b).1 ∈ fits s') {Q : Prime → Prop} {I : Type} {k : I → Idele x.K} {R : Prime → I → Prop} {e : Prime → I}
  (q : ∀ P, Q P → R P (e P)) (r : ∀ {w} (a : Fin T.m → D × ℝ) {g}, 0 < w → g ∈ fits s → g ∈ fits s' → 1 ≤ modulus g →
    Precedes O.W (conf O.W w a s g x.frame) (fun i => conf O.W w a s' ((x.idele (k i))⁻¹ * g) x.frame) R)
include h' f' q r

omit m in
theorem falls_at (p : 0 < ε) : ∀ᶠ z in remote C.Z, ∀ g ∈ fits s, g ∈ fits s' → ∀ c : Cl x.K, (∀ b, 1 ≤ modulus ((x.idele c.out)⁻¹ * (g * (T.label b).1))) →
    ∀ᶠ t in twisted C, Q t.P → cmFun s' x g T ((z, c) * (t.u, (k (e t.P) : Cl x.K))) ≤ cmFun s x g T (z, c) + ε := by
  filter_upwards [eventually_count_le T.mark p] with z le g m m' c ratio
  have a b := mul_mem (mul_mem (inv_mem (h.mem c.out)) m) (f b)
  have a' b := mul_mem (mul_mem (inv_mem (h'.mem c.out)) m') (f' b)
  filter_upwards [le (precedes_testConfiguration T fun b _ => r _ (T.degree_pos b) (a b) (a' b) (mul_assoc _ g _ ▸ ratio b)) (isPoint_testConfiguration T h.kind a)] with t le o
  have := le _ (q _ o) (isPoint_testConfiguration T h'.kind fun b => by rw [mul_assoc]; exact mul_mem (inv_mem (h'.mem _)) (a' b))
  rw [testConfiguration_one, testConfiguration_one] at this
  rwa [Prod.mk_mul_mk, h'.cmFun_eq m' f' (u := c.out * k (e t.P)) (by simp), map_mul, mul_inv_rev, mul_assoc]

theorem falls (m' : g ∈ fits s') : Falls C (cmFun s x g T) (cmFun s' x g T) Q fun P => k (e P) := fun _ p =>
  ((h.falls_at f h' f' q r p).prod_mk (eventually_all.2 fun b => eventually_ratio x (g * (T.label b).1))).mono fun _ a => a.1 g m m' _ a.2
end

theorem isOrbit : IsOrbit C i (cmFun s x g T) where
  mem _ := countAt_mem ..
  near ε e := by
    obtain ⟨r, p, leg⟩ := countAt_near_leg T (half_pos e)
    refine ⟨r, p, _, QuotientGroup.isOpenMap_coe.image_mem_nhds (((by fun_prop : Continuous fun u => g⁻¹ * x.idele u * g).tendsto' 1 1 (by simp)).eventually
      (countAt_near T f (half_pos e))), (leg.prod_inl _).mono fun y leg ⟨z, c⟩ d ⟨u, near, eq⟩ => ?_⟩
    have := near (mul_mem (mul_mem (inv_mem m) (h.mem u)) m) _ (mul_mem (inv_mem (h.mem (u * y.2.out))) m) x.frame z
    rw [← h.cmFun_eq m f (c := c) (by simp [eq]), show _ * (g⁻¹ * x.idele u * g) = (x.idele y.2.out)⁻¹ * g by rw [map_mul]; group] at this
    rw [cmFun]; linarith [abs_le.1 (leg z d (point O s ((x.idele y.2.out)⁻¹ * g) x.frame))]
  falls := h.falls m f h f (e := (·.under i)) (by exact fun _ q => ⟨rfl, q⟩) (fun a _ w m _ => h.precedes a w m) m
end IsCM

variable {K : Type} [Field K] [NumberField K] (i : K →+* Qbar)

omit [Datum] [Claims O.W] in
theorem tendsto_along : Tendsto (fun y => (y.1, (y.2 : Cl K)⁻¹)) (C.along i) (ends (C.W.artin i)) :=
  .inf (tendsto_comap_iff.2 tendsto_comap) (tendsto_principal_principal.2 fun _ => id)

omit [Datum] [Claims O.W] in
theorem tendsto_out : Tendsto (fun y => (y.1, y.2.out⁻¹)) (ends (C.W.artin i)) (C.along i) :=
  .inf (tendsto_comap_iff.2 tendsto_comap) (tendsto_principal_principal.2 (by simp))

end Legs

namespace TrueCover
open GaussianFoundations GaussianFoundations.Motives Filter Topology CM SteinbergForms.Legs
variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] (C : TrueCover O) {K : Type} [Field K] [NumberField K] (i : K →+* Qbar)

instance : (C.along i).NeBot := (tendsto_out i).neBot

theorem along_le : Tendsto Prod.fst (C.along i) (remote C.Z) := tendsto_comap.mono_left inf_le_left

theorem tendsto_real_ends : Tendsto (fun t => (C.Z.real t, Ideles.real K t)) atTop (ends (C.W.artin i)) :=
  tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_real_remote _), tendsto_principal.2 (.of_forall (real_mem_rel C.W i))⟩

variable [Datum]

theorem real_mem_pairs (t) : (C.Z.real t, dilate (-t)) ∈ C.pairs := by rw [mem_pairs, det_dilate, neg_neg]; exact real_mem_rel ..

variable [Claims O.W] [C.Usual] (x : CM.Special)

theorem tendsto_limit (g) (T : C.Test) : Tendsto (fun y => T.countAt (far O.W (x.idele y.2 * g) x.frame) y.1) (C.along x.emb)
    (𝓝 (limit (C.W.artin x.emb) (cmFun ∅ x g T) 1)) :=
  ((((isCM_special_emb x).isOrbit (by simp) (by simp)).tendsto 1).comp (tendsto_along _)).congr fun y => by
    rw [Function.comp, one_mul, (isCM_special_emb x).cmFun_eq (by simp) (by simp) (u := y.2⁻¹) (by rfl), map_inv, inv_inv]; rfl

theorem cmCount_eq (g T) : C.cmCount x g T = limit (C.W.artin x.emb) (cmFun ∅ x g T) 1 := (C.tendsto_limit x g T).liminf_eq

theorem tendsto_cmCount (g) (T : C.Test) : Tendsto (fun y => T.countAt (far O.W (x.idele y.2 * g) x.frame) y.1) (C.along x.emb) (𝓝 (C.cmCount x g T)) :=
  C.cmCount_eq .. ▸ C.tendsto_limit x g T

theorem cmCount_le (T : C.Test) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ y in C.along x.emb, ∀ g, modulus g = 1 → C.cmCount x g T ≤ T.countAt (far O.W (x.idele y.2 * g) x.frame) y.1 + ε := by
  have h := isCM_special_emb (O := O) x
  have t := ((tendsto_ends _ 1).congr one_mul).comp (tendsto_along (C := C) x.emb)
  filter_upwards [(tendsto_along _).eventually (mem_ends _), t.fst.eventually (h.falls_at (T := T) (by simp) h (by simp) (Q := fun P => Ideles.pnorm (P.under x.emb) = P.p) (e := (·.under x.emb))
    (by exact fun _ q => ⟨rfl, q⟩) (fun a _ w m _ => h.precedes a w m) (half_pos e)), t.snd.eventually (eventually_all.2 fun b => eventually_ratio x (T.label b).1)]
    with y m k ratio g one
  have o := h.isOrbit (g := g) (T := T) (by simp) (by simp)
  have := le_of_tendsto (o.tendsto _) (o.eventually_le_of (k g (by simp) (by simp) (y.2 : Ideles.Class x.K)⁻¹ (by simpa [one] using ratio)) (half_pos e))
  dsimp only [Function.comp] at this
  nth_rw 1 [← one_mul (y.1, _), o.limit_mul 1 m] at this
  rwa [← cmCount_eq, h.cmFun_eq (by simp) (by simp) (u := y.2⁻¹) (by rfl), map_inv, inv_inv, add_assoc, add_halves] at this

theorem exists_mixed_count : ∃ γ, C.Z.pos γ = 0 ∧ ∀ g ∈ fits {column}, ∀ T : C.Test, (∀ b, (T.label b).1 ∈ fits {column}) →
    Tendsto (fun t => T.countAt (mixed O.W (dilate t * g)) (γ * C.Z.real t)) atTop (𝓝 (C.cmCount .std g T)) := by
  obtain ⟨u, a, r⟩ := Claims.exchange (W := O.W) (.inl ⟨rfl, rfl⟩)
  obtain ⟨v, b, r'⟩ := Claims.exchange (W := O.W) (.inr ⟨rfl, rfl⟩)
  have base x : Abelian.type ∅ column x = Abelian.embeddingQbar place x := by simp [Abelian.type_empty]
  obtain ⟨γ, zero, h⟩ := exists_limit_eq (C := C) (i := Abelian.embeddingQbar place) (j := Abelian.type {column} column) (Q := Prime.Inert)
    (e := fun P => ((u P)⁻¹ : Ideles.Idele M)) (e' := fun P => ((v P)⁻¹ : Ideles.Idele M)) (fun P σ f k => ⟨σ, f, fun x => by
      obtain k | k := k
      · simpa [Abelian.type_of_mem, base] using congr($k (NumberField.IsCMField.complexConj M x))
      · exact base x ▸ congr($k x)⟩) (by simp [Ideles.pos_mk, a]) (by simp [Ideles.pos_mk, b])
  refine ⟨γ, zero, fun g m T f => ?_⟩
  have far := isCM_special_emb (O := O) .std
  have mix := isCM_std (O := O)
  rw [cmCount_eq, ← h (far.isOrbit (by simp) (by simp)) (mix.isOrbit m f)
    (far.falls (by simp) (by simp) mix f (k := Inv.inv) (R := fun P w => P.Inert ∧ u P = w) (by simp) (fun a _ w _ m _ => by simpa using r a w m) m)
    (mix.falls m f far (by simp) (k := Inv.inv) (R := fun P w => P.Inert ∧ v P = w) (by simp) (fun a _ w m _ _ => by simpa using r' a w m) (by simp))]
  refine (((mix.isOrbit m f).tendsto (γ, 1)).comp (C.tendsto_real_ends _)).congr fun t => ?_
  rw [Function.comp, Prod.mk_mul_mk, mix.cmFun_eq m f (u := Ideles.realIdele M t) (by rw [one_mul]; rfl), Special.idele_real]
  congr 3; exact inv_eq_of_mul_eq_one_left (by simp [dilate, ← map_mul, ← Ideles.realIdele_add, neg_div])

end TrueCover
end SteinbergForms
