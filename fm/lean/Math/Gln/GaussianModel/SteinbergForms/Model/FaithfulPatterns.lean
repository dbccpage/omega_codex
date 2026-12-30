import Gln.GaussianModel.SteinbergForms.Model.LimitFieldEmbedding
import Gln.GaussianModel.SteinbergForms.Model.Scopes
import Gln.GaussianModel.SteinbergForms.Theta.Faithful.Main
import Gln.GaussianModel.SteinbergForms.Theta.KernelFormula
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic

noncomputable section

namespace SteinbergForms
open NumberField GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology CM Theta

namespace Model
variable {L : Lin} {Θ : L.Sub (Unit ⊕ Unit)}

theorem exists_turn [Tensor L] (h : IsPacking Θ) : ∃ ψ : Emb L L, (∀ X : L.Sub Unit, ψ X = turn Θ X) ∧ ∀ Y : L.Sub Unit, ∃ X, ψ X = Y := by
  obtain ⟨θ, u, rfl⟩ := Laurent.Op.exists_unit h
  exact ⟨Laurent.Op.turnEmb u, fun _ => rfl, fun Y => by
    obtain ⟨ξ, rfl⟩ := u
    refine ⟨turn ξ⁻¹.1.graph Y, (Laurent.Op.turn_eq_iff ξ.isUnit).2 fun v => (Laurent.Op.apply_mem_turn ξ⁻¹.isUnit).symm.trans (iff_of_eq ?_)⟩
    exact congrArg _ (funext fun i => congr($ξ.inv_mul (v i)))⟩

theorem le_turn [Tensor L] (h : IsPacking Θ) {X : L.Sub Unit} (i : Indep X Θ) : X ≤ turn Θ X := fun x m => by
  obtain ⟨y, a, b⟩ := mem_turn.1 (tens_turn_le (B := (⊤ : L.Sub Unit)) h i (x := fun _ => x ()) (by
    rw [eq_of_le_of_rk_le le_top (rk_turn h (⊤ : L.Sub Unit)).ge]; simpa [Lin.Sub.tens]))
  exact mem_turn.2 ⟨fun _ => y ((), ()), by simp [Lin.Sub.tens] at a; exact a (), fun _ => b _⟩

theorem turn_step [Tensor L] [Complete L] (h : IsPacking Θ) {A : Type} (p q : Theta.Pattern L A) (x t)
    (e : ∀ s ν, (q.config x s ν).span q.mark = (p.config x s ν).span fun a => turn Θ (p.mark a)) : q.step x t = turn Θ (p.step x t) := by
  obtain ⟨ψ, eq, onto⟩ := exists_turn h
  have count {α : Type} [Finite α] (c : Config L α) (Y : α → _) : (c.count fun a => ψ (Y a)) = c.count Y := by
    obtain ⟨S, s, a, b⟩ := Site.exists_large ((eventually_on Θ).and (eventually_all.2 fun a => eventually_on (Y a)))
    obtain ⟨g, -, d⟩ := exists_copies Unit Set.countable_empty c.countable s (Set.empty_disjoint _)
    have o {X : L.Sub Unit} (h : On S X) : On (c.move (g ())).sitesᶜ X := On.mono h (d ()).subset_compl_right
    have k (i) : ψ ((c.move (g ())).ker i) = (c.move (g ())).ker i := Eq.symm <| eq_of_le_of_rk_le
      (eq _ ▸ le_turn h (On.indep ((c.move (g ())).on i) a (d ()).symm))
      (ψ.rk_eq _).le
    rw [← c.count_move (g ()), ← c.count_move (g ()) Y, Config.count_eq fun i => o (b i), Config.count_eq fun i => o (eq _ ▸ Class.turn _ a (b i)),
      ← ψ.rk_eq (Config.sol _ Y)]
    simp only [Config.sol, Hom.map_inter, Hom.map_sup, k]
  have span {α : Type} [Finite α] (c : Config L (Option α)) (Y : α → _) : (c.span fun a => ψ (Y a)) = ψ (c.span Y) := eq_of_forall_ge_iff fun Z => by
    obtain ⟨Z, rfl⟩ := onto Z
    have k (Z) : c.countIn (fun a => ψ (Y a)) (ψ Z) = c.countIn Y Z := 
      .trans (congrArg c.count (funext fun a => by cases a <;> rfl)) (count c fun a => a.elim Z Y)
    rw [Emb.le_iff, Config.span_le, Config.span_le, k, ← k ⊤, Lax.map_top]
  simp only [Pattern.step, e, ← eq, span, Emb.map_iSup, Emb.map_iInf]

variable [Datum] {O : SteinbergRankThree.Origin}

theorem exists_merged {I : Type} [Countable I] (X : I → (constants O.L).lin.Sub Unit) (t) : ∃ Θ, IsPacking Θ ∧ ∀ i, On {t} (turn Θ (X i)) := by
  obtain ⟨_, n, -, p, o⟩ := RankTwoForms.exists_merge (fun i => (constants O.L).incl (X i)) Set.countable_empty (Set.notMem_empty t)
  obtain ⟨Θ, rfl⟩ := (constants O.L).exists_incl n
  exact ⟨Θ, SubField.isPacking_of_emb _ p, fun i => (constants O.L).incl.on_iff.1 (by simpa using o i)⟩

variable [Sheaves O.L] [Places O.L] [Legs.Claims O.W] (C : TrueCover O) [C.Large]

theorem exists_finitary {p : NeutralPattern O} (level : p.AtLevel) {l l'} (d : C.farValue p l ≠ C.farValue p l') :
    ∃ q : NeutralPattern O, (q.AtLevel ∧ ∃ S : Set Site, S.Finite ∧ q.In (On S)) ∧ C.farValue q l ≠ C.farValue q l' := by
  obtain ⟨s, t, ne⟩ := exists_pair_ne Site
  obtain ⟨Θ, a, marks⟩ := exists_merged p.mark s
  obtain ⟨Ξ, b, o⟩ := exists_merged (fun x : ℚ × Bool => p.label (bif x.2 then .Iio x.1 else (.Iio x.1)ᶜ)) t
  obtain ⟨ψ, e, -⟩ := exists_turn b
  simp only [← e] at o
  have label : (p.label.image ψ).In (On {t}) := (p.label.image ψ).in_of_generators Real.borel_eq_generateFrom_Iio_rat (On.closed _) fun V m => by
    obtain ⟨x, rfl⟩ := Set.mem_iUnion.1 m; exact ⟨o (x, true), o (x, false)⟩
  let q : NeutralPattern O := { p with
    mark i := turn Θ (p.mark i), label := p.label.image ψ, uniform := p.uniform.image _
    apart := ⟨_, _, Set.countable_singleton s, Set.countable_singleton t, Set.disjoint_singleton.2 ne, marks, label⟩ }
  refine ⟨q, ⟨level, {s} ∪ {t}, Set.toFinite _, fun i => On.inl (marks i), fun V => On.inr (label V)⟩, mt (fun h => ?_) d⟩
  refine ultralimit_eq_iff.2 ((ultralimit_eq_iff.1 h).congr fun y => ?_)
  replace a := a.hom (constants O.L).incl.toHom
  have k (x t) := turn_step a (p.map (constants O.L).incl) (q.map (constants O.L).incl) x t fun s ν =>
    congrArg (((p.map (constants O.L).incl).config x s ν).span ·) (funext fun i => map_turn (constants O.L).incl.toHom Θ (p.mark i))
  rw [(Pattern.hasIntegral ..).dist_eq (Pattern.hasIntegral ..), (Pattern.hasIntegral ..).dist_eq (Pattern.hasIntegral ..)]
  simp only [k, dist_turn a]; rfl

theorem exists_central {g : NormOneGroup D FullAdeleRing} (r : G.realPart g = 1) (s : ∀ v h, (ℓ : 𝓞 F) ∉ v.asIdeal → ∃ r : v.adicCompletion F, Addr.fin v h g.1.1 = algebraMap _ _ r) :
    ∃ (k : NormOneGroup D FullAdeleRing) (z : FullAdeleRingˣ), central z = k.1 ∧ Full.toGc k = Full.toGc g ∧ ∀ v h, (ℓ : 𝓞 F) ∉ v.asIdeal → Addr.fin v h k.1.1 = Addr.fin v h g.1.1 := by
  let z : FullAdeleRing := 1 + Away.proj ∅ (Away.idem primesOverEll) * (algebraMap F _ (n : F)⁻¹ * trd g.1.1 - 1)
  have real : realMat (algebraMap FullAdeleRing (Full D) z) = 1 := funext fun w => ((realSplit D ∅ w).mat_algebraMap z).trans <| by
    have : (realSplit D ∅ w).val (algebraMap F _ (n : F)⁻¹ * trd g.1.1) = 1 := by
      rw [map_mul, ← RingHom.comp_apply, map_inv₀, ← Split.trace_mat, show (realSplit D ∅ w).mat g.1.1 = 1 from congr(($r w).1)]; simp [Nat.cast_add_one_ne_zero]
    simp only [z, map_add, map_mul _ (Away.proj _ _), map_sub, this, map_one]; simp
  have bad (v h) (l : (ℓ : 𝓞 F) ∈ v.asIdeal) : Away.fin v h z = 1 := by simp [z, Away.ev_idem_of_mem (mem_primesOverEll.2 l)]
  have good (v h) (l : (ℓ : 𝓞 F) ∉ v.asIdeal) : algebraMap _ _ (Away.fin v h z) = Addr.fin v h g.1.1 := by
    obtain ⟨r, e⟩ := s v h l
    have : CharZero (v.adicCompletion F) := charZero_of_injective_algebraMap (algebraMap F _).injective
    have t : Away.fin v h (trd g.1.1) = n * r := by simpa using congrArg trd e
    rw [e]; congr 1; simp [z, Away.ev_idem (mt mem_primesOverEll.1 l), t, Nat.cast_add_one_ne_zero]
  have one : z ^ n = 1 := FaithfulSMul.algebraMap_injective FullAdeleRing (Full D) <| Addr.ext_real (by simp [real]) fun v h => by
    by_cases l : (ℓ : 𝓞 F) ∈ v.asIdeal
    · simp [bad v h l]
    rw [Addr.fin_algebraMap, map_pow, show Away.fin v h z ^ n = 1 by simpa using congrArg reducedNorm₂ (good v h l)]; simp
  let k : NormOneGroup D FullAdeleRing := ⟨central (.ofPowEqOne z n one n_ne_zero), mem_G.2 (by simpa)⟩
  have e (v h) (l : (ℓ : 𝓞 F) ∉ v.asIdeal) : Addr.fin v h k.1.1 = Addr.fin v h g.1.1 := (Addr.fin_algebraMap ..).trans (good v h l)
  have f (v h) (l : (ℓ : 𝓞 F) ∉ v.asIdeal) : Addr.fin v h (Full.toG (k * g⁻¹)).1.1 = algebraMap (v.adicCompletion F) _ 1 := (Full.fin_addr_eq_iff h).2 <| by
    change Addr.fin v _ (k.1.1 * g.1⁻¹.1) = _
    rw [map_mul, e _ _ l, ← map_mul]; simp
  refine ⟨k, _, rfl, mul_inv_eq_one.1 ?_, e⟩
  rw [← map_inv, ← map_mul]
  refine G.toGc_eq_one.2 (G.mem_unseen.2 ⟨fun w => ?_, fun v h l => ⟨1, f v h l⟩, fun v h l => (f v h (ell_notMem_of_addrLevel l)).trans (map_one _)⟩)
  rw [Full.realPart_toG_eq_one.2 (by rw [map_mul, map_inv, r, inv_one, mul_one]; exact funext fun w => Subtype.ext (congrFun real w))]
  exact one_mem _

end Model

theorem TrueCover.exists_separates [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] (C : TrueCover O) [C.Large] :
    ∃ J : Set (NeutralPattern O), J.Countable ∧ (∀ p ∈ J, p.AtLevel ∧ ∃ S : Set Site, S.Finite ∧ p.In (On S)) ∧ C.Separates J := by
  obtain ⟨J, sub, c, e⟩ := TopologicalSpace.isOpen_biUnion_countable {p : NeutralPattern O | p.AtLevel ∧ ∃ S : Set Site, S.Finite ∧ p.In (On S)}
    (fun p => {g : NormOneGroup D FullAdeleRing | C.farValue p (g.1, 0) ≠ C.farValue p (1, 0)}) fun p _ => isOpen_ne_fun ((C.continuous_farValue p).comp (by fun_prop)) continuous_const
  have key {p : NeutralPattern O} (l : p.AtLevel) {g : NormOneGroup D FullAdeleRing} (d : C.farValue p (g.1, 0) ≠ C.farValue p (1, 0)) : ∃ p ∈ J, C.farValue p (g.1, 0) ≠ C.farValue p (1, 0) :=
    bex_def.1 (Set.mem_iUnion₂.1 (e.ge (Set.mem_iUnion₂.2 (bex_def.2 (Model.exists_finitary C l d)))))
  refine ⟨J, c, sub, ?_, fun g r s h => ?_⟩
  · obtain ⟨v, q⟩ := exists_addrPlace
    obtain ⟨p, l, g, r, -, d⟩ := C.exists_farValue_ne one_lt_addrLevel coprime_addrLevel q
    exact (key l d).imp fun _ => .imp_right fun d => ⟨g, funext fun w => Subtype.ext (congrFun r w), d⟩
  obtain ⟨k, z, e, same, fin⟩ := Model.exists_central r s
  obtain ⟨a, f⟩ := C.exists_eq_of_fixes one_lt_addrLevel coprime_addrLevel (z := z) (by simp [e]) fun p l => by
    by_contra d
    obtain ⟨p, m, d⟩ := key l (e ▸ d)
    exact d (.trans (by simpa using Model.farValue_unseen C (sub m).1 (h := k * g⁻¹) (by simp [same]) g.1 0) (h p m))
  exact ⟨a, fun v _ q => by rw [← fin v _ (ell_notMem_of_addrLevel q), ← e, ← f v q]; exact Addr.fin_algebraMap ..⟩

end SteinbergForms
