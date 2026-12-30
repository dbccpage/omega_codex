import Gln.ZilberPink.SiegelEffective.EffectiveHeightBound.PowerBounds
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Part04
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Part03
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Relations
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Defs
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Geometry
import Gln.ZilberPink.Siegel.HeightBound.Classes.LevelFieldPlaces
import Gln.ZilberPink.Siegel.HeightBound.Classes.OneClass
import Gln.ZilberPink.Siegel.HeightBound.Classes.ClassLemmas
import Gln.ZilberPink.Siegel.HeightBound.Classes.TwoKindsOfClasses
import Gln.ZilberPink.Siegel.HeightBound.Classes.AllClasses
import Gln.ZilberPink.Siegel.HeightBound.Classes.HeightBound
set_option autoImplicit false
noncomputable section
attribute [local irreducible] SiegelEffective.E
section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym Tot Fib IsCov UpperHalfPlaneSet₃ actF actV)
open SiegelZilberPink.ScaleAuxiliaryFunction (AZ IntegralClosureRat K0 val intPolyEval Model Sep Sat HasPolyHouseBound PS)
set_option maxHeartbeats 800000 in
theorem effective_height_intermediate_implication : GEOn → EffectiveCoveringBound → EffectiveRelationStatement → ThetaSystemHouseBound → GenericSystemSpecialisation → RelationIdealOfValues → DecompositionGroupFraction → PeriodicAlgebraicAsymptotic → PU2 → EmbeddingCountDegreeBound → AutFixesOfCongruent → BranchCoordinates → LimitsAtCusp → FiniteOrbitAverage → FiniteOrbitUnionCount →
    StabiliserThetaAction → PlaceConditionsTransport → PlaceAtBranch → AxSchanuelOnArc.J2 → AxSchanuelOnArc.J2g → AxSchanuelOnArc.C2b → LVn := by
  intro hGEO hCOV hARI hHSU hSPC hSTB hDecompositionGroupFraction hPU1 hPU2 hDEG hSEP hBRA hLIM hSH hUN hACT hPLC hBRP hJ2 hJg secondComplexityImplication g M m n lv R₀ hR hL₀ hm₀ hn₀
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, b₁, hCOV⟩ := hCOV g M m n lv R₀ hR hL₀ hm₀ hn₀
  obtain ⟨c2, b₂, hARI⟩ := hARI g M m n lv R₀ hR hL₀ hm₀ hn₀
  obtain ⟨c3, b₃, hGEO⟩ := hGEO g c2 (Fin n) _ (hR.E 5) (SiegelEffective.up0 5 hL₀.1.g_le) b₂ (SiegelEffective.up0 5 ((Fintype.card_fin n).trans_le hn₀))
  rw [SiegelEffective.E_E] at b₃
  obtain ⟨_, hHSU⟩ := hHSU g M m n lv.1 M0
  obtain ⟨_, hDEG⟩ := hDEG g M m n lv
  refine ⟨(c1 + 1) * c3 + 1 + (c1 + 1) + M + c3, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 17) b₁)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 17) b₃)
    have b2 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 17 hL₀.1.le.1)
    refine SiegelEffective.up (SiegelEffective.step (k := 17) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), ?_⟩
  intro L _ _ _ I c₀ t τ τ' S X Z T ξ ev N 𝔥 N₀ v K hD hZ had hv hN
  have X2 := hD.two
  have pw : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨Jp, 𝒮, Γ, ρ, hC, s, hs, s1, s2, s3, s4⟩ := hCOV L I c₀ t τ τ' S X Z T ξ ev N hD ((pw (by omega)).trans hZ)
  replace hC := hC.mono (pw (Nat.le_add_right c1 1))
  have XY : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, per, R, hP, hG⟩ := hGEO (Fin m) (X ^ (c1 + 1) : ℕ) (hO Jp) 𝒮 Γ ρ (by exact_mod_cast X2.trans XY)
    hC.size ⟨MvPolynomial.rename (finSuccEquiv n) Jp, by simp [hO]⟩ hC.cov hC.hs hC.conn hC.blk hC.four hC.fibreOrbitsLe₂
    (hARI L I c₀ S X Z T ξ ev N _ Jp 𝒮 Γ ρ hD.mod X2 XY hC)
  have hL := hLIM g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ Jp 𝒮 Γ ρ r y k β per R hD hC hP
  have hκ : ∀ i, ∃ κ : Sp g, (∃ s, 0 < s ∧ AsymptoticExpAtImInfty (fun u => (β i u).2 I.z) s) → t.isLeft → κ ∈ stab g M ∧ Cong 32 κ.1 1 ∧
      ∃ b, thetaNull₂ M (sym b) c₀ ≠ 0 ∧ Lim (fun u => prV false (β i u).1) b ∧
        Lim (fun u => prV true (β i u).1) (actV κ b) := fun i => by
    by_cases h : (∃ s, 0 < s ∧ AsymptoticExpAtImInfty (fun u => (β i u).2 I.z) s) ∧ t.isLeft
    · obtain ⟨κ, h1, h2⟩ := (hL i h.1).1 h.2
      exact ⟨κ, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  have hb := hD.mod.basis
  have xq : ∀ i, ξ i ∈ IntegralClosureRat T := fun i => mem_ratIntegralClosure_of_natCast_mul_mem hD.mod.pos (hD.mod.hs i).1
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := optionCoord_finSuccEquiv (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, ScaleAuxiliaryFunction.val_mul ev (xq _) (ScaleAuxiliaryFunction.aeval_mem _ xq Q), hD.mod.ev_eq, e, zero_mul]
    exact (hC.cov.mem s hs).1 (by simp [intPolynomialToComplex, hO, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.ev_eq, e, ScaleAuxiliaryFunction.val_zero])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) XY)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  have s2' : sym (prV false s.2.1) = τ := s2
  rcases hG s hs 𝔥 N₀ v K κ (s2' ▸ had) hv hN' with hsm | ⟨Nb, Nb0, NbL, hl⟩
  · left
    rw [s2'] at hsm
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := hsm
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨Jp, Nb, hC.nd, hC.deg.trans (pw (by omega)), Nb0, (le_two_pow_pow_of_le_exp_pow X2 NbL).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp lN lX => ?_⟩
  have Ml : M < l := lt_trans (lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < X)) (pw (by omega))) lX
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lv.1; omega)
  have hF : ∀ i v', (∃ s, 0 < s ∧ AsymptoticExpAtImInfty (fun u => (β i u).2 I.z) s) →
      Frac K c3 fun γ : Γ => lam ρ l v v' (κ i) (R i) γ t := by
    intro i v' h
    rcases t with ⟨T0, c₁⟩ | t
    · obtain ⟨k1, k2, b, -, k3⟩ := hκ i h rfl
      refine (hl l lp lN i).1 ⟨b, k3⟩ (fun e => S0 ?_) v'
      have vH : prV false s.2.1 ∈ AxSchanuelOnArc.HS g := (hC.pts s hs).1.1
      have e2 : τ' = act (κ i).1 τ := by
        rw [← s3, ← s2', t2, e]
        exact ((hJg g _).2 _ ((hJ2 g).2.2.2 _ _ vH).1).2.1
      obtain ⟨-, _, hk⟩ := hACT g M lv c₀ (κ i) k1 fun a b => dvd_trans (by norm_num) (k2 a b)
      rw [← hD.mod.ev_eq, hD.ty.2.2.2.1, ScaleAuxiliaryFunction.val_sub ev (xq _) (xq _), hD.mod.ev_eq, hD.mod.ev_eq,
        (hD.loc.2.2.2.2.2 c₁).1, (hD.loc.2.2.2.2.2 c₁).2, e2, (hk τ hD.loc.1 hD.loc.2.2.1).2.1, sub_self]
    · exact (hl l lp lN i).2 ((hL i h).2 rfl)
  obtain ⟨u₀, ui, OC, hO, hOrd⟩ := hPU2 n r y hP.pos hP.ind
  have uH := hOrd.1
  obtain ⟨q₀, hq₀⟩ := secondComplexityImplication _ _ _ _ 𝒮 Γ hC.cov hC.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, und, hφ, hσ⟩ := hSPC g M m n lv L I c₀ T ξ _ Jp 𝒮 Γ ρ l hb xq hC lo _ hq₀ ui
  obtain ⟨ev', e1, -⟩ := hφ s hs
  have eT : (fun j => val ev' (T j)) = fun j => val ev (T j) := funext fun j =>
    (optionCoord_finSuccEquiv (fun j => val ev' (T j)) j).symm.trans (by rw [← e1.1, s1, optionCoord_finSuccEquiv])
  haveI := (hDEG L I c₀ S X Z T ξ ev N l G hD.mod X2 lp.pos ok).1
  have Uq : ∀ a, G.U a ∈ IntegralClosureRat T ∧ G.U' a ∈ IntegralClosureRat T := fun a => by
    have := (hHSU L I c₀ S X Z T ξ ev N l G hD.mod X2 lo ok).2.1 a
    have p0 : 0 < 2 ^ g * N := mul_pos (by positivity) hD.mod.pos
    exact ⟨mem_ratIntegralClosure_of_natCast_mul_mem p0 (by push_cast; exact this.1), mem_ratIntegralClosure_of_natCast_mul_mem p0 (by push_cast; exact this.2)⟩
  have ov : ScaleAuxiliaryFunction.Over (intPolyEval T) (MvPolynomial.X 0) (OC.comap G.j) := fun x => by
    have e : G.j (intPolyEval T x) = intPolyEval (fun i => ray r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (intPolyEval T) = intPolyEval fun i => ray r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun und.1 (finSuccEquiv n i)
        rw [optionCoord_finSuccEquiv] at this
        simpa [intPolyEval] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(hPLC g M L ℂ G.j OC l v v 0 (intPolyEval T x) G.U G.U' t).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (ray r y u₀, actF γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.cov.stable _ γ.2 _ ((hP.br i).2 u₀ uH)
  choose σ σa σu using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), actF (x * a).1 (β i u₀) = actF x.1 (actF a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((hJ2 _).2.2.2 a.1 _ (hC.hs _ ((hP.br i).2 u₀ uH))).2.2.2 x.1) rfl
  have eqv : ∀ i i' (a b x : Γ), res (G.K T ξ) (σ i a) = res (G.K T ξ) (σ i' b) →
      res (G.K T ξ) (σ i (x * a)) = res (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [res_eq_iff G T ξ (σu _ _) (σu _ _)] at e ⊢
    have pa := (hC.pts _ (mem i a)).1
    have pb := (hC.pts _ (mem i' b)).1
    simp only [key, Prod.mk.injEq] at e ⊢
    rw [mul, mul, (hC.equi x _ (mem i a)).1, (hC.equi x _ (mem i a)).2, (hC.equi x _ (mem i' b)).1,
      (hC.equi x _ (mem i' b)).2]
    exact ⟨e.1, normalisedNulls_act_eq_of_eq hACT lv (hC.st _ _) lp.pos pa.1 pa.2.2.1 pb.1 pb.2.2.1 e.2.1,
      normalisedNulls_act_eq_of_eq hACT lv (hC.st _ _) lp.pos pa.2.1 pa.2.2.2.1 pb.2.1 pb.2.2.2.1 e.2.2⟩
  obtain ⟨H, H1, H2, H3⟩ := exists_ker ρ (32 * l ^ 2 * M ^ 2) (by have := lp.pos; positivity)
  have fixH : ∀ i (a : Γ), ∀ h ∈ H, res (G.K T ξ) (σ i (h * a)) = res (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [res_eq_iff G T ξ (σu _ _) (σu _ _)]
    have pa := (hC.pts _ (mem i a)).1
    simp only [key, Prod.mk.injEq]
    rw [mul, (hC.equi h _ (mem i a)).1, (hC.equi h _ (mem i a)).2]
    obtain ⟨-, _, a1⟩ := hACT g M lv c₀ _ (hC.st false h).1 (hC.st false h).2
    obtain ⟨-, _, a2⟩ := hACT g M lv c₀ _ (hC.st true h).1 (hC.st true h).2
    exact ⟨rfl, ((a1 _ pa.1 pa.2.2.1).2.2 l lp.pos).2 (H3 h hh _), ((a2 _ pa.2.1 pa.2.2.2.1).2.2 l lp.pos).2 (H3 h hh _)⟩
  obtain ⟨I₀, hI⟩ := exists_fin fun ι : G.K T ξ →ₐ[K0 T] L =>
    ∃ σ : L ≃ₐ[K0 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = res _ σ
  have hI' : (⋃ i, Set.range fun γ => res (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := hSTB g M m n lv L I c₀ T ξ _ Jp 𝒮 Γ ρ l G hb xq Uq hC lp.pos ok hφ s' h1
      obtain rfl : ray r y u₀ = w := und.1.trans (by simpa only [ScaleAuxiliaryFunction.aut_T] using up.1.symm)
      obtain ⟨β', b1, rfl⟩ := hP.thr u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' b1
      exact ⟨i, ⟨γ, hγ⟩, (res_eq_iff G T ξ (σu _ _) up).2 (by rw [e u₀ uH])⟩
  obtain ⟨F1, F2⟩ := hDecompositionGroupFraction n L T hb (G.K T ξ) _ I₀ ov hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (σu i 1).2.1 I.z
    rw [this]; simpa using x0
  have asy : ∀ i, OC.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ AsymptoticExpAtImInfty (fun u => (β i u).2 I.z) s := fun i h => by
    have ai := (hBRA g M m n lv L I c₀ T ξ _ Jp 𝒮 Γ ρ r y (β i) hb xq hC (hP.br i)).1 I.z
    obtain ⟨s, -, h2⟩ := hPU1 _ r y _ ai ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (hOrd.2.2 _ _ _ _ (integralOnRay_one_and_asymptoticExp_one r y).1 ai (integralOnRay_one_and_asymptoticExp_one r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have brp := fun i (γ : Γ) v' (h : OC.valuation ((β i u₀).2 I.z) < 1) =>
    hBRP g M m n lv L I c₀ t X T ξ _ Jp 𝒮 Γ ρ r y (β i) (per i) l (R i) γ (κ i) u₀ OC v v' hb xq hD.ty x0 hC (hP.br i)
      hOrd (z0 i) lp Ml (hP.per i).1 (hP.per i).2.2 (hP.uni i false).1 (hP.uni i false).2 (hκ i (asy i h))
  refine ⟨G, ev', OC.comap G.j, { hD with mod := { hD.mod with
      ev_eq := fun i => by rw [← e1.2.1 i, s4]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, by rw [← s2, ← s3]; exact e1.2.2,
    hSEP g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ Jp 𝒮 Γ ρ l G hD hC lp lo ok, ov, fun tl s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := F1 (res _ s')
    have e : PlaceOfEmbedding₇ G T ξ (OC.comap G.j) (res _ s') = PlaceOfEmbedding₇ G T ξ (OC.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := place_L₂ G T ξ hPLC I (OC.comap G.j) s' l v v t
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := place_C G T ξ hPLC I OC (σu i γ) v v t
    rw [e] at a
    exact a.2.1.1 (b.2.1.2 ((brp i γ v (b.1.1 (a.1.2 h))).1 tl))
  · obtain ⟨B, hB⟩ := exists_fin fun ι : G.K T ξ →ₐ[K0 T] L =>
      (PlaceOfEmbedding₇ G T ξ (OC.comap G.j) ι).valuation (G.x T ξ I.z) < 1 ∧
        PP l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (PlaceOfEmbedding₇ G T ξ (OC.comap G.j) ι) t
    have sat : Sat (OC.comap G.j) B := fun ι h ι' h2 => by
      have e : PlaceOfEmbedding₇ G T ξ (OC.comap G.j) ι = PlaceOfEmbedding₇ G T ξ (OC.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := hUN _ k K c3 (fun i => Set.range fun γ => res (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := F2 B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : c3 ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (K0 T) (G.K T ξ) := by rw [f]; ring
          _ ≤ c3 * I₀.card * Module.finrank (K0 T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : OC.valuation ((β i u₀).2 I.z) < 1
        · exact hSH Γ _ (fun γ => res (G.K T ξ) (σ i γ)) (fun γ => lam ρ l v v' (κ i) (R i) γ t) B K c3 H (eqv i i) (fixH i) (fun a ha => (brp i a v' h).2
            ((place_C G T ξ hPLC I OC (σu i a) v v' t).2.2.1 ((hB _).1 ha).2)) (hF i v' (asy i h))
        · have : ((B : Set _) ∩ Set.range fun γ => res (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((place_C G T ξ hPLC I OC (σu i a) v v' t).1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := place_L₂ G T ξ hPLC I (OC.comap G.j) s' l v v' t
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end SiegelZilberPink.SiegelHeightBound
end

section
namespace SiegelZilberPink.SiegelHeightBound.OneClassEstimate
open Matrix Complex
open SiegelZilberPink.ScaleAuxiliaryFunction (AZ IntegralClosureRat K0 val intPolyEval Model Sep Sat HasPolyHouseBound PS)
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House)
set_option maxHeartbeats 1600000 in
theorem exists_exponent_fF_le_pow (n c2 c3 c4 c5 c6 R₀ : ℕ) (hR : SiegelEffective.Big R₀) (bn : n ≤ R₀) (bc2 : c2 ≤ R₀) (bc3 : c3 ≤ R₀) (bc4 : c4 ≤ R₀) (bc5 : c5 ≤ R₀) (bc6 : c6 ≤ R₀) :
    ∃ c : ℕ, c ≤ SiegelEffective.E 1 R₀ ∧ ∀ X, 2 ≤ X → ∀ l N, l ≤ fY n c2 X ^ c6 → N ≤ (X + l) ^ c4 →
    fF n c2 c5 X l ((X + l) ^ c3) N ≤ X ^ c := by
  have hR₁ : SiegelEffective.BoundedByPower _ (fR n) := ((SiegelEffective.BoundedByPower.const _).mul SiegelEffective.BoundedByPower.id).mul SiegelEffective.BoundedByPower.id
  have hK : SiegelEffective.BoundedByPower _ (fK n c2) := ((SiegelEffective.BoundedByPower.const _).mul (hR₁.mul (((SiegelEffective.BoundedByPower.const (n + 4)).add
    (((SiegelEffective.BoundedByPower.id.pow c2).add (SiegelEffective.BoundedByPower.const 1)).mul hR₁)).pow n))).add (SiegelEffective.BoundedByPower.const 1)
  have hY : SiegelEffective.BoundedByPower _ (fY n c2) := (((SiegelEffective.BoundedByPower.id.add hK).pow c2).add (SiegelEffective.BoundedByPower.id.pow c2)).add SiegelEffective.BoundedByPower.id
  have hl : SiegelEffective.BoundedByPower _ (fun X => fY n c2 X ^ c6) := hY.pow c6
  have hW := (SiegelEffective.BoundedByPower.id.add hl).pow c3
  have hN := (SiegelEffective.BoundedByPower.id.add hl).pow c4
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR₁)).add (SiegelEffective.BoundedByPower.const 2)).pow c5
  have hD := (SiegelEffective.BoundedByPower.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, e₁, hc⟩ := SiegelEffective.BoundedByPower.ex <| (((hN.mul hD).add (hN.mul (hE.add (SiegelEffective.BoundedByPower.const 1)))).add
    (((SiegelEffective.BoundedByPower.id.mul (hE.add (SiegelEffective.BoundedByPower.id.mul hD))).add SiegelEffective.BoundedByPower.id).add hl)).add (SiegelEffective.BoundedByPower.id.pow c2)
  refine ⟨c, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 bn)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 bc2)
    have b2 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 bc3)
    have b3 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 bc4)
    have b4 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 bc5)
    have b5 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 bc6)
    refine SiegelEffective.up (SiegelEffective.step (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact b3 _
      | with_reducible exact b4 _
      | with_reducible exact b5 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + fY n c2 X ^ c6) ^ c4 := h2.trans (by gcongr)
  have h4 : (X + l) ^ c3 ≤ (X + fY n c2 X ^ c6) ^ c3 := by gcongr
  generalize (X + l) ^ c3 = W at h4
  unfold fF fE
  beta_reduce
  gcongr
theorem core_n (hAX : ScaleAuxiliaryFunction.AXn) (hST : ScaleAuxiliaryFunction.MinpolyConstantTermBound) (hLV : LVn) (hH : EffectiveThetaSystemHouseBound) (hD : EffectiveDegreeBound) (hLOC : MarkedPlaceCondition) (hDIV : LocalDivisionAtPlace) (hVAL : FunctionValuesHouseBound)
    (hPRF : NormProductFormula) (hP : EffectiveAuxiliaryPrime) (g M m n : ℕ) (lv : IsGoodLevelWithMarking g M) (R₀ : ℕ) (hR : SiegelEffective.Big R₀) (hL₀ : SiegelEffective.LevelHypotheses g M R₀)
    (hm₀ : m ≤ R₀) (hn₀ : n ≤ R₀) : ∃ c : ℕ, c ≤ SiegelEffective.E 21 R₀ ∧ ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : Idx g M m) (c₀ : LevelCharacteristic g M) (t : ThetaNullType g M) (τ τ' : Pt g) (k : Fld) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : IntegralClosureRat T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : MatrixTensorSquare₂ g ℤ)
    (v' : ℕ → MatrixTensorSquare₂ g ℤ) (𝒬 : Finset ℕ), Dat I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    Adm' 𝔥 τ → IsProj 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → MM l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (un l c₀ τ) (un l c₀ τ') O t) →
    Small τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, b₂, hLV⟩ := hLV g M m n lv R₀ hR hL₀ hm₀ hn₀
  obtain ⟨c3, b₃, hH⟩ := hH g M m n lv.1 (level_pos₂ lv) R₀ hR hL₀.1.g_le hL₀.1.le.1 hm₀ hn₀
  obtain ⟨c4, b₄, hD⟩ := hD g M m n lv R₀ hR hL₀ hm₀ hn₀
  obtain ⟨c5, b₅, hAX⟩ := hAX n R₀ hR hn₀
  obtain ⟨c6, b₆, hP⟩ := hP R₀ hR
  obtain ⟨c, b₇, hc⟩ := exists_exponent_fF_le_pow n c2 c3 c4 c5 c6 _ (hR.E 20) (SiegelEffective.up0 20 hn₀) b₂ (SiegelEffective.up b₃) (SiegelEffective.up b₄) (SiegelEffective.up b₅) (SiegelEffective.up b₆)
  rw [SiegelEffective.E_E] at b₇
  refine ⟨c, b₇, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd hZ hz had hpr hk hN₀ hQ => ?_⟩
  clear b₂ b₃ b₄ b₅ b₆ b₇
  have X2 := hd.two
  have hc2 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X X2 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hLV L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (fK n c2 X) hd (hc2.trans hZ) had hpr hN₀ with
    h | ⟨J, Nb, hJ, hJd, Nb0, hNb, hl⟩
  · exact .inl (small_mono h (by exact_mod_cast hc2))
  right
  obtain ⟨l, lp, Yl, lY, lN⟩ := hP (fY n c2 X) Nb (X2.trans (Nat.le_add_left _ _)) Nb0
    (hNb.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have Xl : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) Yl
  obtain ⟨G, ev', O, hd', ok, hto, sep, ov, hex, hB⟩ := hl l lp lN
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) Yl)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ ev' N l G hd'.mod X2 odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ ev' N l G hd'.mod X2 lp.pos ok
  have hF := hc X X2 l _ lY hN
  have N0 : 0 < Module.finrank (K0 T) (G.K T ξ) := Module.finrank_pos
  have W0 : 0 < (X + l) ^ c3 := pow_pos (by omega) _
  have XW : X ^ c3 ≤ (X + l) ^ c3 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, ψ0, hψ, hψB⟩ := hAX L T hd'.mod.basis κ x ((X + l) ^ c3) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono XW (pow_le_pow_right₀ one_le_two XW)) hJ hJd sep ov sat
    (ax_num N0 W0 hBc)
  have hdeg : ScaleAuxiliaryFunction.deg T (ψ : L) ≤ Module.finrank (K0 T) (G.K T ξ) := deg_le _ ψ
  generalize Module.finrank (K0 T) (G.K T ξ) = N₁ at hF N0 hψ hψB hdeg
  generalize (X + l) ^ c3 = W at hF W0 hψ hψB
  have eD : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have eM : N₁ * W * fR n X = X * ((n + 3) * (N₁ * W)) * X := by unfold fR; ring
  rw [eD] at hψ
  change HasPolyHouseBound T (ψ : L) _ (2 ^ fE n c5 X W N₁) at hψ
  rw [eM] at hψB
  unfold fF at hF
  have D0 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ hψB D0
  generalize fE n c5 X W N₁ = E at hF hψ
  have x0 : val ev' (ψ : L) ≠ 0 := fun e => ψ0 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ ev' ψ D E N₁ Z hd'.mod.indep hψ hdeg (by omega) (by omega) e))
  have B1 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := hVAL m _ L _ X Z T ξ ev' N ψ D _ hd'.mod B1 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := hPRF k (Fin m) y (y I.z) (val ev' ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le B1 (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, pN⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, wy, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (comap_lt _ O' _).1 wp
      have pN' : ¬ p ∣ N := fun h => pN (h.mul_right _)
      have vN := val_cop O' vp pp pN'
      have v2N : O'.valuation (2 * N : ℂ) = 1 := by
        have := val_cop O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) pN'
        simpa using this
      have hM' := hM O' rfl l lp Xl (by rintro rfl; exact pN (Dvd.intro_left _ rfl))
      refine hDIV m n L _ X Z T ξ ev' N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 ov vN wy fun σ h1 h2 => ?_
      exact hψB _ (hB σ h1 (hLOC g M m n lv L I c₀ t τ τ' _ X Z T ξ ev' N l G v (v' l) O' (pl O σ) hd' lp odd ok hto
        hz' v2N wy hM' (valuationOver_conjugatePlace_of_over ov σ) ((comap_lt _ O _).2 h1) h2 fun ht => hex ht σ h1)))
  have l2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hlog : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) l2
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := end_num (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) D0)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := sum_log_le (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have s3 := log_le_of_pow (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have s4 : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith
theorem cls_n : ScaleAuxiliaryFunction.EffectiveAlgebraicBoundSecond → ScaleAuxiliaryFunction.AXn → ScaleAuxiliaryFunction.MinpolyConstantTermBound → EffectiveThetaRelationBound → LVn → EffectiveThetaSystemHouseBound → EffectiveDegreeBound → MarkedPlaceCondition → LocalDivisionAtPlace → FunctionValuesHouseBound → NormProductFormula → EffectiveAuxiliaryPrime → EffectiveSingleClassBound := by
  intro h2 hAX hST hREL hLV hH hD hLOC hDIV hVAL hPRF hP g M m lv R₀ hR₀ hL₀ hm₀
  choose cn bn hcn using fun n => core_n hAX hST hLV hH hD hLOC hDIV hVAL hPRF hP g M m n lv (max R₀ n)
    (hR₀.mono (le_max_left _ _)) (hL₀.mono (le_max_left _ _)) (le_max_of_le_left hm₀) (le_max_right _ _)
  obtain ⟨c1, b₁, hR⟩ := hREL g M m R₀ hR₀ hL₀.1.g_le hL₀.1.le.2 hm₀
  obtain ⟨C, b₂, hC1, hC⟩ : ∃ C, C ≤ SiegelEffective.E 21 R₀ ∧ c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, SiegelEffective.up b₁,
    fun n hn => by have := bn n; rwa [max_eq_left (hn.le.trans hm₀)] at this⟩
  obtain ⟨C', b₃, h2⟩ := h2 m C _ (hR₀.E 21) (SiegelEffective.up0 21 hm₀) b₂
  rw [SiegelEffective.E_E] at b₃
  refine ⟨C' * (C + 1), (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 29) b₂)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 29) b₃)
    refine SiegelEffective.up (SiegelEffective.step (k := 29) hR₀ ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz had hpr P2 hk hN hQ => ?_⟩
  clear b₁ b₂ b₃ bn
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) P2 with ⟨G, Q, G0, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, PX, XP, mod, hdiv⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have G1 : 0 < G.natAbs := Int.natAbs_pos.2 G0
    have s1 := sum_log_le 𝒬 G1 fun p hp => by
      obtain ⟨pp, -, w, wp, wy, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := val_cop w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (ScaleAuxiliaryFunction.aeval_mem w wy Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := log_le_of_pow (a := P ^ C') G1 (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have s3 : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have X2 : 2 ≤ X := P2.trans PX
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left XP _)
    exact_mod_cast this
  rcases hcn n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨X2, mod, hdiv, hat, hR _ L _ X _ T ξ ev N' I t mod X2 (up _ hC1) (is_map (algebraMap k ℂ) his PX)⟩
    (up _ (hC n nm)) hz had hpr (hk.trans PX) (hN.trans (Nat.pow_le_pow_right two_pos PX)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, wy, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, wy, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt PX hl)⟩) with h | h
  · exact .inl (small_mono h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 PX)) top))
end SiegelZilberPink.SiegelHeightBound.OneClassEstimate
end

section
namespace SiegelZilberPink.SiegelHeightBound.OneClassEstimate
open Matrix Complex NumberField IsDedekindDomain
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem idx_n (g M : ℕ) : ∃ (m : ℕ) (I : Idx g M m), m = 4 * (M ^ (2 * g) + 1) ∧ ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : LevelCharacteristic g M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (LevelCharacteristic g M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, by simp [two_mul], fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 h6 h7 h8 i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem small_or_sum_log_prime_le (hC : EffectiveSingleClassBound) (hH : HeightChangeOfField) (g M m : ℕ) (lv : IsGoodLevelWithMarking g M) (R₀ : ℕ) (hR : SiegelEffective.Big R₀)
    (hL₀ : SiegelEffective.LevelHypotheses g M R₀) (hm₀ : m ≤ R₀) : ∃ c : ℕ, c ≤ SiegelEffective.E 31 R₀ ∧ ∀ (I : Idx g M m) (c₀ : LevelCharacteristic g M) (t : ThetaNullType g M)
    (τ τ' : Pt g) (k : Fld) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : MatrixTensorSquare₂ g ℤ) (v' : ℕ → MatrixTensorSquare₂ g ℤ)
    (𝒬 : Finset ℕ) (H : ℝ), 0 ≤ H → IsThetaPointOfPair I c₀ τ τ' (fun i => y i) → IsOfThetaNullType I P y t → y I.z ≠ 0 → Adm' 𝔥 τ → IsProj 𝔥 N v →
    2 ≤ P → Module.finrank ℚ k ≤ P ^ 2 → N ≤ 2 ^ P →
    (∀ i, Height.logHeight₁ (y i) ≤ (4 ^ g + 4) * (P ^ 2 * H) + 2 * P ^ 2) →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
        M + 2 * g < l → l ≠ p → MM l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (un l c₀ τ) (un l c₀ τ') O t) →
    Small τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨c, b₁, hC⟩ := hC g M m lv R₀ hR hL₀ hm₀
  obtain ⟨c', e₁, hc⟩ := SiegelEffective.BoundedByPower.ex <| ((((((SiegelEffective.BoundedByPower.const (m * (4 ^ g + 4))).mul ((SiegelEffective.BoundedByPower.id.pow 2).mul SiegelEffective.BoundedByPower.id)).add (SiegelEffective.BoundedByPower.id.pow 2)).add SiegelEffective.BoundedByPower.id).add
    (SiegelEffective.BoundedByPower.const (M + 2 * g))).pow c).add ((SiegelEffective.BoundedByPower.const (m * 2)).mul (SiegelEffective.BoundedByPower.id.pow 2))
  refine ⟨c', (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 30) b₁)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 30 hm₀)
    have b2 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 30 hL₀.1.g_le)
    have b3 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 30 hL₀.1.le.1)
    refine SiegelEffective.up (SiegelEffective.step (k := 30) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact b3 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 H H0 hat his hz had hpr P2 hk hN hy hQ => ?_⟩
  have hc := hc P P2
  beta_reduce at hc
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = m * (4 ^ g + 4) * (P ^ 2 * P) + P ^ 2 + P + (M + 2 * g) := ⟨_, rfl⟩
  rw [← hQ'] at hc
  have PQ : P ≤ Q := by omega
  have hc' : (Q : ℝ) ^ c + m * 2 * P ^ 2 ≤ P ^ c' := by exact_mod_cast hc
  have n1 : (0 : ℝ) ≤ m * 2 * P ^ 2 := by positivity
  rcases hC I c₀ t τ τ' k y 𝔥 N Q v v' 𝒬 hat (is_map (RingHom.id k) his PQ) hz had hpr (P2.trans PQ) (by omega)
    (hN.trans (Nat.pow_le_pow_right two_pos PQ)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, wy, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, wy, wz, fun O e l lp hl => hM O e l lp (by omega) (by omega)⟩) with h | h
  · exact .inl (small_mono h (by linarith))
  refine .inr (h.trans ?_)
  have h1 := ((hH k k _ y).2.2).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have Q1 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have h2 : (m : ℝ) * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by
    have : m * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by omega
    exact_mod_cast this
  have h3 : (Height.logHeight fun o : Option (Fin m) => o.elim 1 y) / Q ≤ H / P + m * 2 * P ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    refine h1.trans ?_
    have a := mul_le_mul_of_nonneg_left h2 (div_nonneg H0 P0.le)
    have b := mul_le_mul_of_nonneg_left Q1 n1
    have e : H / P * (m * (4 ^ g + 4) * (P ^ 2 * P)) = m * ((4 ^ g + 4) * (P ^ 2 * H)) := by field_simp
    rw [e] at a
    nlinarith
  linarith
end SiegelZilberPink.SiegelHeightBound.OneClassEstimate
end

section
namespace SiegelZilberPink.SiegelHeightBound.OneClassEstimate
open Matrix Complex NumberField
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House)
variable {g M : ℕ}
theorem small_or_sum_log_le_first (hC : EffectiveSingleClassBound) (hH : HeightChangeOfField) (h1 : MarkingConjugateProjector) (hJ : ConjugateValuations) (hT0 : T0) (lv : IsGoodLevelWithMarking g M) (R₀ : ℕ) (hR : SiegelEffective.Big R₀)
    (hL₀ : SiegelEffective.LevelHypotheses g M R₀) : ∃ c : ℕ, c ≤ SiegelEffective.E 32 R₀ ∧ ∀ (τ : Pt g) (k : Fld)
    [NumberField k] (c₀ : LevelCharacteristic g M) (u : LevelCharacteristic g M → k) (𝔥 : Lie g) (N P : ℕ) (v : MatrixTensorSquare₂ g ℤ) (T : Finset (LevelCharacteristic g M))
    (φ : k →+* ℂ) (c₁ : LevelCharacteristic g M) (𝒬 : Finset ℕ) (H : ℝ), ThetaPointInField M k τ → thetaNull₂ M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = ratio M c₀ τ c) → Adm' 𝔥 τ → IsProj 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → 𝒬.Nonempty → (∀ p ∈ 𝒬, R1 k u T φ c₁ p) →
    Small τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨m, I, e₀, hI⟩ := idx_n g M
  obtain ⟨c, b₁, hw⟩ := small_or_sum_log_prime_le hC hH g M m lv _ (hR.E 1) (hL₀.mono (SiegelEffective.le_E 1 R₀)) (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hL₀.1.le.2)
    refine SiegelEffective.up (SiegelEffective.step (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done))
  rw [SiegelEffective.E_E] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v T φ c₁ 𝒬 H hin n0 hu had hpr P2 hk hN H0 hh ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := level_pos₂ lv
  obtain ⟨z1, z4⟩ := zeta_pow M0
  have n8 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, hne, pp₁, pM₁, O₁, σ₁, vp₁, in₁, hφ₁, un₁, -⟩ := hQ p₁ hp₁
  have fζ := inertia_fixes_rootOfUnity in₁ (val_cop O₁ vp₁ pp₁ fun h => ((Nat.Prime.dvd_mul pp₁).1 h).elim
    (fun h => pM₁ (h.trans (Dvd.dvd.trans (by norm_num) lv.1))) fun h => pM₁ (pp₁.dvd_of_dvd_pow h)) z1
  obtain ⟨τ', -, -, -, hτ', s, s0, hs⟩ := (hT0 g M M0 lv.2.2.1).1 σ₁ (by rw [← z4, map_pow, fζ]) τ hin.1
  have hs' : ∀ c, thetaNull₂ M τ' c = s * σ₁ (thetaNull₂ M τ c) := fun c => congrFun hs c
  have hu' : ∀ c, φ (u c) = ratio M c₀ τ' c := fun c => by
    rw [← hφ₁, hu, ratio, ratio, hs', hs', map_div₀, mul_div_mul_left _ _ s0]
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := big_field k φ
  obtain ⟨y, yz, yζ, yχ, yχ', yu, yu', yρ, -, hall⟩ := hI k' (ι (u c₁) - ι' (u c₁)) (ι ⟨_, hin.2.2.1⟩)
    (∏ c ∈ T, ι (u c))⁻¹ (∏ c ∈ T, ι' (u c))⁻¹ (fun c => ι (u c)) (fun c => ι' (u c))
    (fun c => (ι (u c) - ι' (u c)) / (ι (u c₁) - ι' (u c₁))) fun _ => 0
  have u0 : ∀ c ∈ T, u c ≠ 0 := fun c hc e => by simpa [e] using un₁ c hc
  have z0 : ι (u c₁) - ι' (u c₁) ≠ 0 := sub_ne_zero.2 fun e => hne (by rw [← hι, ← hι', e])
  have hat : IsThetaPointOfPair I c₀ τ τ' fun i => y i :=
    ⟨hin.1, hτ', n0, by rw [hs']; exact mul_ne_zero s0 ((map_ne_zero σ₁).2 n0), by simp only [yζ, hι],
      fun c => ⟨by simp only [yu, hι, hu], by simp only [yu', hι', hu']⟩⟩
  have his : IsOfThetaNullType I P y (.inl (T, c₁)) := by
    refine ⟨hT, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [yχ, yu]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι).2 (u0 c hc))
    · simp only [yχ', yu']
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι').2 (u0 c hc))
    · rw [yz, yu, yu']
    · rw [yz, yu, yu', yρ, mul_div_cancel₀ _ z0]
  have alg : ∀ x : k', IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  choose! v' hv' using fun l => h1 g M m lv I c₀ (T, c₁) τ τ' _ P 𝔥 N v l hat (is_map (algebraMap k' ℂ) his le_rfl)
    (fun i => alg _) had hpr
  have dP : (Module.finrank ℚ k' : ℝ) ≤ P ^ 2 := by exact_mod_cast hk'.trans (Nat.pow_le_pow_left hk 2)
  have hj : ∀ (j : k →+* k') c, Height.logHeight₁ (j (u c)) ≤ P ^ 2 * H := fun j c => by
    have a := (hH k k' _ ![u c, 1]).1 j
    have e : j ∘ ![u c, 1] = ![j (u c), 1] := by funext i; fin_cases i <;> simp
    rw [e, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at a
    exact a.trans (mul_le_mul dP (hh c) (Height.zero_le_logHeight₁ _) (by positivity))
  have hd : ∀ c, Height.logHeight₁ (ι (u c) - ι' (u c)) ≤ P ^ 2 + 2 * (P ^ 2 * H) := fun c => by
    have a := Height.logHeight₁_sub_le (ι (u c)) (ι' (u c))
    rw [totalWeight_eq_finrank] at a
    have l2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')) l2
    linarith [hj ι c, hj ι' c]
  have hp : ∀ j : k →+* k', Height.logHeight₁ (∏ c ∈ T, j (u c))⁻¹ ≤ 4 ^ g * (P ^ 2 * H) := fun j => by
    rw [Height.logHeight₁_inv]
    have := (Height.logHeight₁_prod_le T fun c => j (u c)).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => hj j c)
    rwa [hT.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have q1 : (0 : ℝ) ≤ P ^ 2 * H := by positivity
  have q2 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have q3 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have ζ1 : ι ⟨_, hin.2.2.1⟩ ^ (8 * M ^ 2) = 1 := by rw [← map_pow, ← map_one ι]; congr 1; exact Subtype.ext z1
  refine hw I c₀ _ τ τ' k' y 𝔥 N P v v' 𝒬 H H0 hat his (by rwa [yz]) had hpr P2
    (hk'.trans (Nat.pow_le_pow_left hk 2)) hN (hall (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hd c₁]
  · rw [ht_root n8 ζ1]; linarith
  · linarith [hp ι]
  · linarith [hp ι']
  · intro c; linarith [hj ι c]
  · intro c; linarith [hj ι' c]
  · intro c; linarith [hd c, hd c₁, ht_div (ι (u c) - ι' (u c)) (ι (u c₁) - ι' (u c₁))]
  · intro _; rw [Height.logHeight₁_zero]; linarith
  intro p hp
  obtain ⟨-, -, pp, pM, O, σ, vp, ine, hφ, un, mem, mx⟩ := hQ p hp
  have lt : ∀ c, O.valuation ((u c : ℂ) - φ (u c)) < 1 := fun c => by
    rw [Valuation.map_sub_swap, ← hφ]
    exact ine _ (hι _ ▸ alg (ι (u c))) (mem c)
  have dm : ∀ c, (u c : ℂ) - φ (u c) ∈ O := fun c => (O.valuation_le_one_iff _).1 (lt c).le
  have un' : ∀ c ∈ T, O.valuation (φ (u c)) = 1 := fun c hc => by
    rw [← sub_sub_cancel (u c : ℂ) (φ (u c)), Valuation.map_sub_eq_of_lt_left _ (by rw [un c hc]; exact lt c), un c hc]
  have wy : ∀ i, (y i : ℂ) ∈ O := by
    refine hall (fun x => (x : ℂ) ∈ O) ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_) (fun c => ?_) fun _ => zero_mem O
    · simpa [hι, hι'] using dm c₁
    · rw [hι]; exact (O.valuation_le_one_iff _).1 (val_root O n8 z1).le
    · rw [← O.valuation_le_one_iff]; simp [hι, Finset.prod_eq_one un]
    · rw [← O.valuation_le_one_iff]; simp [hι', Finset.prod_eq_one un']
    · rw [hι]; exact mem c
    · rw [hι']; simpa using sub_mem (mem c) (dm c)
    · rw [← O.valuation_le_one_iff]
      simpa [hι, hι'] using div_le_one_of_le₀ (mx c) zero_le
  refine ⟨pp, not_two lv pM, O.comap (algebraMap k' ℂ), (comap_lt _ O _).2 (by simpa using vp), wy,
    (comap_lt _ O _).2 (by simpa [yz, hι, hι'] using lt c₁), fun O' e l lp Pl _ hl => ?_⟩
  obtain ⟨σ', ine', hσ'⟩ := hJ k' O O' σ e.symm ine
  have vp' : O'.valuation (p : ℂ) < 1 := by
    have := (comap_lt (algebraMap k' ℂ) O (p : k')).2 (by simpa using vp)
    rw [← e, comap_lt] at this
    simpa using this
  refine hv' l lp (lp.odd_of_ne_two (by omega)) O' σ' (valuation_level_mul_prime_eq_one pp lp pM hl vp') (fun i => ?_) ine' fun c => ?_
  · have : y i ∈ O.comap (algebraMap k' ℂ) := wy i
    rwa [← e] at this
  · have a : σ (y (I.u c)) = y (I.u' c) := by rw [yu, yu', hι, hι', hφ]
    exact (hσ' _ (y (I.u c)).2 (a ▸ (y (I.u' c)).2)).trans a
theorem small_or_sum_log_le_second (hC : EffectiveSingleClassBound) (hH : HeightChangeOfField) (h2 : TameInertiaMarking) (lv : IsGoodLevelWithMarking g M) (R₀ : ℕ) (hR : SiegelEffective.Big R₀)
    (hL₀ : SiegelEffective.LevelHypotheses g M R₀) : ∃ c : ℕ, c ≤ SiegelEffective.E 32 R₀ ∧ ∀ (τ : Pt g) (k : Fld)
    [NumberField k] (c₀ : LevelCharacteristic g M) (u : LevelCharacteristic g M → k) (𝔥 : Lie g) (N P : ℕ) (v : MatrixTensorSquare₂ g ℤ) (a : LevelCharacteristic g M → ℕ)
    (c₁ : LevelCharacteristic g M) (𝒬 : Finset ℕ) (H : ℝ), ThetaPointInField M k τ → thetaNull₂ M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = ratio M c₀ τ c) → Adm' 𝔥 τ → IsProj 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → (∃ T, Qtr T ∧ ∀ c ∈ T, u c ≠ 0) → (∀ c, a c ≤ P) → 𝒬.Nonempty →
    (∀ p ∈ 𝒬, R2 k u a c₁ p) → Small τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  classical
  obtain ⟨m, I, e₀, hI⟩ := idx_n g M
  obtain ⟨c, b₁, hw⟩ := small_or_sum_log_prime_le hC hH g M m lv _ (hR.E 1) (hL₀.mono (SiegelEffective.le_E 1 R₀)) (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hL₀.1.le.2)
    refine SiegelEffective.up (SiegelEffective.step (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done))
  rw [SiegelEffective.E_E] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v a c₁ 𝒬 H hin n0 hu had hpr P2 hk hN H0 hh ⟨T, hT, T0⟩ ha ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := level_pos₂ lv
  obtain ⟨z1, -⟩ := zeta_pow M0
  have n8 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨z0, a0, ⟨b, hb⟩, -⟩ := hQ p₁ hp₁
  obtain ⟨y, yz, yζ, -, -, yu, yu', yρ, yρ', hall⟩ := hI k (u c₁) ⟨_, hin.2.2.1⟩ 0 0 u u
    (fun c => u c ^ a c₁ / u c₁ ^ a c) fun c => (u c ^ a c₁ / u c₁ ^ a c)⁻¹
  have hat : IsThetaPointOfPair I c₀ τ τ fun i => y i :=
    ⟨hin.1, hin.1, n0, n0, by simp only [yζ], fun c => ⟨by simp only [yu, hu], by simp only [yu', hu]⟩⟩
  have his : IsOfThetaNullType I P y (.inr (Finset.univ.filter fun c => u c = 0, a, c₁)) := by
    refine ⟨by simpa using z0, a0, ha, by rw [yz, yu], fun c => by rw [yu, yu'], fun c hc => by simpa [yu] using hc,
      fun c hc => ⟨?_, ?_⟩, ⟨T, hT, Finset.disjoint_left.2 fun c hc => by simpa using T0 c hc⟩, b,
      fun c hc => by simpa using hb c hc⟩
    · rw [yu, yz, yρ, mul_div_cancel₀ _ (pow_ne_zero _ z0)]
    · rw [yρ, yρ']
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using hc)) (pow_ne_zero _ z0))
  have P1 : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (by omega)
  have q0 : (P : ℝ) * H ≤ P ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) H0
  have q1 : H ≤ P * H := le_mul_of_one_le_left H0 P1
  have q2 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have q3 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hp : ∀ c c', Height.logHeight₁ (u c ^ a c') ≤ P * H := fun c c' => by
    rw [Height.logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (ha c')) (hh c) (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have ζ1 : (⟨_, hin.2.2.1⟩ : k) ^ (8 * M ^ 2) = 1 := Subtype.ext z1
  refine hw I c₀ _ τ τ k y 𝔥 N P v (fun _ => 0) 𝒬 H H0 hat his (by rwa [yz]) had hpr P2
    (hk.trans (Nat.le_self_pow two_ne_zero P)) hN (hall (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hh c₁]
  · rw [ht_root n8 ζ1]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · intro c; linarith [hh c]
  · intro c; linarith [hh c]
  · intro c; linarith [hp c c₁, hp c₁ c, ht_div (u c ^ a c₁) (u c₁ ^ a c)]
  · intro c; rw [Height.logHeight₁_inv]; linarith [hp c c₁, hp c₁ c, ht_div (u c ^ a c₁) (u c₁ ^ a c)]
  intro p hp
  obtain ⟨-, -, -, pp, pM, w, π, vp, π0, π1, mx, ord⟩ := hQ p hp
  have mem : ∀ c, u c ∈ w := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · rw [e]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, ord c e]; exact pow_le_one' π1.le _
  have un : ∀ c, u c ^ a c₁ / u c₁ ^ a c = 0 ∨ w.valuation (u c ^ a c₁ / u c₁ ^ a c) = 1 := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · left; rw [e, zero_pow a0.ne', zero_div]
    · right
      rw [map_div₀, map_pow, map_pow, ord c e, ord c₁ z0, ← pow_mul, ← pow_mul, mul_comm]
      exact div_self (pow_ne_zero _ ((map_ne_zero _).2 π0))
  refine ⟨pp, not_two lv pM, w, vp, hall (· ∈ w) (mem c₁) ((w.valuation_le_one_iff _).1 (val_root w n8 ζ1).le)
    (zero_mem w) (zero_mem w) mem mem (fun c => ?_) fun c => ?_,
    by rw [yz, ord c₁ z0]; exact pow_lt_one' π1 a0.ne', fun O e l lp Pl Ml hl => ?_⟩
  · rcases un c with e | e
    · rw [e]; exact zero_mem w
    · exact (w.valuation_le_one_iff _).1 e.le
  · rcases un c with e | e
    · rw [e, _root_.inv_zero]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, map_inv₀, e, inv_one]
  subst e
  have e1 := ord c₁ z0
  rw [← map_pow] at e1
  refine h2 g M lv c₀ τ k 𝔥 N v l (a c₁) O _ π hin n0 had hpr lp Ml
    (valuation_level_mul_prime_eq_one pp lp pM hl (by simpa using (comap_lt _ O _).1 vp)) π.2 (fun e => π0 (Subtype.ext e))
    ((comap_lt _ O _).1 π1) (fun x hx h => (comap_le _ O ⟨x, hx⟩ π).1 (mx _ ((comap_lt _ O _).2 h))) ?_
    fun h => absurd (Nat.le_of_dvd a0 h) (not_le.2 (lt_of_le_of_lt (ha c₁) Pl))
  rw [yz, ← map_pow]
  exact le_antisymm ((comap_le _ O _ _).1 e1.le) ((comap_le _ O _ _).1 e1.ge)
end SiegelZilberPink.SiegelHeightBound.OneClassEstimate
end

section
namespace SiegelZilberPink.SiegelHeightBound.OneClassEstimate
open Matrix Complex NumberField
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House)
variable {g M : ℕ}
theorem rad_n : EffectiveSingleClassBound → MarkingConjugateProjector → TameInertiaMarking → ConjugateValuations → HighVanishingPrimesBound → HeightChangeOfField → T0 → L5 → SiegelNullsSystem → EffectiveHeightStatement := by
  intro hC h1 h2 hJ hB hH hT h5 _ g M lv R₀ hR hL₀
  classical
  obtain ⟨c1, b₁, cl1⟩ := small_or_sum_log_le_first hC hH h1 hJ hT lv R₀ hR hL₀
  obtain ⟨c2, b₂, cl2⟩ := small_or_sum_log_le_second hC hH h2 lv R₀ hR hL₀
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (LevelCharacteristic g M) = q := ⟨_, rfl⟩
  have b₃ : q ≤ R₀ := by rw [← hq]; simpa [two_mul] using hL₀.1.le.2
  have pA : SiegelEffective.BoundedByPower _ (gA q) := (((SiegelEffective.BoundedByPower.const 3).mul SiegelEffective.BoundedByPower.id).mul (SiegelEffective.BoundedByPower.const _)).add (SiegelEffective.BoundedByPower.const 1)
  have pN : SiegelEffective.BoundedByPower _ (gN q) := ((SiegelEffective.BoundedByPower.const q).mul ((SiegelEffective.BoundedByPower.const _).mul (SiegelEffective.BoundedByPower.id.mul (SiegelEffective.BoundedByPower.const q)))).add
    ((SiegelEffective.BoundedByPower.const q).mul ((pA.pow q).mul (SiegelEffective.BoundedByPower.const q)))
  have pP : SiegelEffective.BoundedByPower _ (gP q) := ((((SiegelEffective.BoundedByPower.const 3).mul SiegelEffective.BoundedByPower.id).mul pN).add pA).add SiegelEffective.BoundedByPower.id
  obtain ⟨c, e₁, hc⟩ := SiegelEffective.BoundedByPower.ex <| (pN.add (SiegelEffective.BoundedByPower.const 1)).mul (pP.pow (c1 + c2))
  refine ⟨c, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 32) b₁)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 32) b₂)
    have b2 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 32 b₃)
    refine SiegelEffective.up (SiegelEffective.step (k := 32) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun τ k _ c₀ y 𝔥 N A P 𝒬 hin n0 hy had hden P2 A0 AP hk hN hQ => or_iff_not_imp_left.2 fun ns => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (normalised_of_admissible had.1)).2.2.2.1 N).1 hden
  have hc' : ((gN q P : ℝ) + 1) * (gP q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P P2
  have PQ : P ≤ gP q P := Nat.le_add_left _ _
  have AQ : gA q P ≤ gP q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have Q1 : (1 : ℝ) ≤ gP q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < gA q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have W0 : (0 : ℝ) ≤ (gP q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (gP q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ gN q P * (gP q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (gP q P : ℝ) ^ c1 ≤ (gP q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ Q1 (Nat.le_add_right _ _)
  have t2 : (gP q P : ℝ) ^ c2 ≤ (gP q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ Q1 (Nat.le_add_left _ _)
  have yn : ∀ c, y c ≠ 0 ↔ thetaNull₂ M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, ratio, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = ratio M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, ratio, ratio, ratio, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, T0⟩ : ∃ T₀, Qtr T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, h𝒯⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.chi τ hin.1
    exact ⟨T, (h𝒯 T).1 hT, fun c hc => (yn c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := cover (ι := (LevelCharacteristic g M × Finset (LevelCharacteristic g M) × (k →+* ℂ) × LevelCharacteristic g M) ⊕
      (LevelCharacteristic g M × (LevelCharacteristic g M → Fin (gA q P)) × LevelCharacteristic g M) ⊕ LevelCharacteristic g M × LevelCharacteristic g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ R1 k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ R2 k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => R3 k (y i.2 / y i.1) (gA q P) p))
    (Sum.elim (fun _ => Height.logHeight y / gP q P + (gP q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / gP q P + (gP q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / gA q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, ine, c₂, mv⟩ := hQ p hp
      obtain ⟨c', y0, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := classify (level_pos₂ lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ T0 _ p A1 pp pM O σ vp ine c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), y0, h⟩, ⟨.inr (.inl (c', a, c₁)), y0, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((cl1 τ k c' _ 𝔥 N (gP q P) v T φ c₁ s _ hin ((yn c').1 (hs p hp).1) (yr c') had hpr (P2.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => ns (small_mono h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((cl2 τ k c' _ 𝔥 N (gP q P) v (fun c => a c) c₁ s _ hin ((yn c').1 (hs p hp).1) (yr c') had hpr
          (P2.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (T0 c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans AQ) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => ns (small_mono h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (gA q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have b1 : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (gA q P ^ q * q) : ℕ) : ℝ) ≤ gN q P :=
    Nat.cast_le.2 (by unfold gN; gcongr)
  have b2 := mul_le_mul_of_nonneg_right b1 (add_nonneg (div_nonneg h0 (zero_le_one.trans Q1)) W0)
  have b3 := third (n := gN q P) h0 P0 (zero_lt_one.trans_le Q1)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have b4 := third (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have b5 : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 A0) (Nat.cast_le.2 AP)
  have b6 := div_nonneg h0 P0.le
  linarith
end SiegelZilberPink.SiegelHeightBound.OneClassEstimate
end

section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House)
theorem ht_n : EffectiveDiscriminantBound → RamifiedPrimeInertia → EffectiveHeightStatement → MumfordTateComplexity.F3 → TightHullExists → SiegelEffective.HTn := by
  intro hD hRam hRad hF hL g M R₀ lv hL₀
  have hR := hL₀.1.big
  have M0 := hL₀.1.pos
  have m16 := lv.1
  have hQ := lv.2.1
  obtain ⟨A0, B, bA, bB, hS⟩ : ∃ A B : ℕ, A ≤ R₀ ∧ B ≤ R₀ ∧ ∀ (τ : Pt g) (k : Fld) [NumberField k] (c₀ : LevelCharacteristic g M)
      (y : LevelCharacteristic g M → k), ThetaPointInField M k τ → thetaNull₂ M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = ratio M c₀ τ c) →
      Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|) :=
    ⟨_, _, le_rfl, le_rfl, hL₀.1.sz⟩
  obtain ⟨cD, b₁, hD⟩ := hD R₀ hR
  obtain ⟨c, b₂, hRad⟩ := hRad g M lv R₀ hR hL₀
  obtain ⟨C, e₁, hC⟩ := SiegelEffective.sum_log M
  refine SiegelEffective.HeightBoundAt.mono (c := 2 * ((A0 + 2 + (B + cD)) * (c + C + 2))) (fun τ k N hin ⟨𝔥, had, hden⟩ => ?_) (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 34 bA)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 34 bB)
    have b2 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 34) b₁)
    have b3 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 34) b₂)
    have b4 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 34 hL₀.1.le.1)
    refine SiegelEffective.up (SiegelEffective.step (k := 34) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact b3 _
      | with_reducible exact b4 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done))
  clear e₁ b₁ b₂
  obtain ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, -⟩ := hQ
  obtain ⟨T, hT, hχ⟩ := hb.chi τ hin.1
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hb.card T hT]; positivity)
  have n0 : thetaNull₂ M τ c₀ ≠ 0 := Finset.prod_ne_zero_iff.1 hχ c₀ hc₀
  set k₀ : Fld := IntermediateField.adjoin ℚ ({ex (1 / (8 * M ^ 2))} ∪ Set.range (ratio M c₀ τ)) with hk₀
  have le : k₀ ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rintro x (rfl | ⟨i, rfl⟩)
    exacts [hin.2.2.1, hin.2.2.2 _ _])
  haveI := hin.2.1
  haveI fd : FiniteDimensional ℚ k₀ :=
    Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion le).injective
  haveI : NumberField k₀ := {}
  have dle : Module.finrank ℚ k₀ ≤ Module.finrank ℚ k :=
    LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
      (IntermediateField.inclusion le).injective
  have ym : ∀ i, ratio M c₀ τ i ∈ k₀ := fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have hin0 : ThetaPointInField M k₀ τ := ⟨hin.1, fd, IntermediateField.subset_adjoin _ _ (Or.inl rfl), fun c' i => by
    have : ratio M c' τ i = ratio M c₀ τ i / ratio M c₀ τ c' := by
      simp only [ratio]; rw [div_div_div_cancel_right₀ n0]
    rw [this]; exact div_mem (ym _) (ym _)⟩
  set y : LevelCharacteristic g M → k₀ := fun i => ⟨_, ym i⟩ with hy
  set d := Module.finrank ℚ k₀ with hd
  have d1 : 1 ≤ d := Module.finrank_pos
  set W : ℝ := Module.finrank ℚ k * Real.log (3 * N) + 2 with hW
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hden.1
  have l1 : 1 ≤ Real.log (3 * N) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have dk : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast d1.trans dle
  have W1 : (Module.finrank ℚ k : ℝ) + 2 ≤ W := by nlinarith
  have W2 : Real.log (3 * N) ≤ W := by nlinarith
  set n := ⌈W⌉₊ with hn
  have nW : W ≤ n := Nat.le_ceil W
  have nW2 : (n : ℝ) ≤ W ^ 2 := by nlinarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ W)]
  have n2 : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have dn : d ≤ n := dle.trans (by exact_mod_cast (by linarith : (Module.finrank ℚ k : ℝ) ≤ n))
  set P := n ^ (A0 + 2 + (B + cD)) with hP
  have nP : n ^ 2 ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have P2 : 2 * n ≤ P := by nlinarith
  have AP : 2 * (A0 + 1) * (d ^ B * d ^ cD) ≤ P := by
    rw [hP, pow_add n (A0 + 2), ← pow_add d]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left dn _)
    have := Nat.lt_two_pow_self (n := A0 + 1)
    calc 2 * (A0 + 1) ≤ 2 ^ (A0 + 2) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_left n2 _
  have NP : N ≤ 2 ^ P := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) P2)
    have a : (3 * N : ℝ) ≤ Real.exp n := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; linarith
    have b : Real.exp n ≤ 4 ^ n := by
      rw [← mul_one (n : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    have : (N : ℝ) ≤ 2 ^ (2 * n) := by rw [pow_mul]; norm_num; linarith
    exact_mod_cast this
  have PR : (2 : ℝ) ≤ P := by exact_mod_cast (by omega : 2 ≤ P)
  have top : (P : ℝ) ^ (c + C + 2) ≤ W ^ (2 * ((A0 + 2 + (B + cD)) * (c + C + 2))) := by
    rw [hP, Nat.cast_pow, ← pow_mul, pow_mul W]
    exact pow_le_pow_left₀ (by positivity) nW2 _
  classical
  rcases hRad τ k₀ c₀ y 𝔥 N _ P ((NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M) hin0 n0
    (fun _ => rfl) had hden (by omega) (by positivity) AP (by omega) NP (fun p hp => by
      obtain ⟨hp, hpM⟩ := Finset.mem_filter.1 hp
      have pp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨O, σ, hO, hI, a, ha, hne⟩ := hRam k₀ p pp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
      refine ⟨pp, hpM, O, σ, hO, hI, ?_⟩
      by_contra hno
      push Not at hno
      have cM : p.Coprime M := (Nat.Prime.coprime_iff_not_dvd pp).2 hpM
      have c8 : p.Coprime (8 * M ^ 2) :=
        Nat.Coprime.mul_right (cM.coprime_dvd_right (Dvd.dvd.trans (by norm_num) m16)) (cM.pow_right 2)
      have hz := hI.fix (val_coprime O hO c8) (ex_root (n := 8 * M ^ 2) (by positivity))
      push_cast at hz
      refine hne (IntermediateField.adjoin_induction ℚ (p := fun x _ => σ x = x) ?_ ?_ ?_ ?_ ?_ ha)
      · rintro x (rfl | ⟨i, rfl⟩)
        exacts [hz, hno i]
      · intro q; simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a _ ha; rw [map_inv₀, ha]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]) with ⟨𝔫, X, hne, ht, hmt, hX, hle⟩ | hsum
  · refine Or.inr ⟨𝔫, X, hne, fun A hA => ((hL g 𝔫 τ).2 ht).2.1 A hA, hmt, ht.1, hX, hle.trans (le_trans ?_ top)⟩
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · left
    have split : ∑ p ∈ (NumberField.discr k₀).natAbs.primeFactors, Real.log p ≤ C + ∑ p ∈
        (NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M, Real.log p := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p ∣ M)]
      refine add_le_add_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        fun p _ _ => Real.log_natCast_nonneg p) hC) _
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd M0 (Finset.mem_filter.1 hp).2))
    have dR : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have h1 := (hS τ k₀ c₀ y hin0 n0 fun _ => rfl).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hD k₀) 1) (by positivity))
    have h2 := num_ht (Height.logHeight_nonneg y) (Nat.cast_nonneg A0) (one_le_pow₀ dR) (one_le_pow₀ dR)
      (Nat.cast_nonneg C) (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ c) (by push_cast; rfl) h1 (split.trans (add_le_add_right hsum _))
    have h3 : Height.logHeight y ≤ (P : ℝ) ^ (c + C + 2) := by
      have a : ((2 * (A0 + 1) * (d ^ B * d ^ cD) : ℕ) : ℝ) ≤ P := by exact_mod_cast AP
      have b : (1 + C : ℝ) ≤ (P : ℝ) ^ C := by
        have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) C
        exact le_trans (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith : (1 + 1 : ℝ) ≤ P) C)
      have b1 : (P : ℝ) ^ C ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have b2 : (P : ℝ) ^ c ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have b0 : (0 : ℝ) ≤ P ^ (c + C) := by positivity
      calc _ ≤ _ := h2
        _ ≤ P * (P * (P : ℝ) ^ (c + C)) := mul_le_mul a (by nlinarith) (by positivity) (by positivity)
        _ = _ := by ring
    have y0 : y ≠ 0 := fun e => by
      have := congrArg (fun f : LevelCharacteristic g M → k₀ => (f c₀ : ℂ)) e
      simp [hy, ratio, n0] at this
    obtain ⟨s, s0, hs⟩ := hF k₀ _ y y0
    refine ⟨by positivity, s / thetaNull₂ M τ c₀, div_ne_zero (by exact_mod_cast s0) n0, fun i => ?_⟩
    have e : (s : ℂ) / thetaNull₂ M τ c₀ * thetaNull₂ M τ i = ((s * y i : k₀) : ℂ) := by
      simp only [hy, ratio, MulMemClass.coe_mul]; field_simp
    rw [e]
    refine ⟨le (s * y i).2, (hs i).1.map (IsScalarTower.toAlgHom ℤ k₀ ℂ), fun σ => ?_⟩
    exact ((hs i).2 (σ.toRingHom.comp (algebraMap k₀ ℂ))).trans (Real.exp_le_exp.2 (h3.trans top))
end SiegelZilberPink.SiegelHeightBound
end
