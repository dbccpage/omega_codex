import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Numerators
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Minimiser
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.GeneralSection
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Lattices

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Filling Cover.Lengths
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {n : ℕ} [n.AtLeastTwo] {ι κ : Type} [Finite ι] [Fintype κ] {C : ι → Chart n} {Q : Common C} {θ e η γ γ' k l c ρ ξ : ℝ} {L V : Set Site} {D E : Fin 2 → ℝ}

theorem act_diag_eq {K : Lin} [Tensor K] [ValuedField K] (f : K.Map Unit Unit) (M : K.Mod Unit) : (diag κ f).act (M.pow κ) = (f.act M).pow κ := by
  have e x i : sub.onMap (diag κ f) x i = sub.onMap f (fun _ => x i) () := by simp [Reduction.ValuationRanks.Valuations.diag]
  ext z; simp only [mem_act, mem_pow, funext_iff, e, Unique.forall_iff]
  exact ⟨fun ⟨_, a, b⟩ j => ⟨_, a j, b j⟩, fun k => ⟨fun j => (k j).choose (), fun j => (k j).choose_spec.1, fun j => (k j).choose_spec.2⟩⟩

theorem rk_germs [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) (l : D ≤ E) : rk (germs Y D E) = rk (Y.frame (.std n D)) := by
  rw [← one_mul (rk _), ← len_lat_ball _ zero_le_one, ← jet_lat Y l, len_image _ _ _ (by rw [jet_lat Y l]; within), ← len_inf_of_le (lat_le_sub _), inf_comm,
    jet_into Y l, inf_comm, len_inf_of_le (lat_le_sub _), len_lat_ball _ zero_le_one, one_mul]

theorem exists_unit_turn {K : Lin} [Tensor K] [ValuedField K] {Θ : K.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) (u : Hall.Unimodular Θ) :
    ∃ f : K.Map Unit Unit, f.graph = Θ ∧ f.act (ball 0) = ball 0 := by
  obtain ⟨f, rfl, -⟩ := FilledFibreForms.exists_dist_turn p
  refine ⟨f, rfl, le_antisymm (act_le_iff.2 fun x h => ?_) fun x h => ?_⟩
  · obtain ⟨v, ⟨g, i⟩, rfl⟩ := (u .fst).le (by simpa using h : x ∈ _)
    rw [Hom.map_graph] at g
    exact (mem_preact _).2 (by rw [Mat.pull_app, Lin.Map.mem_graph.1 g]; exact (mem_prod.1 ((ball_prod 0).ge i)).2)
  · obtain ⟨v, ⟨g, i⟩, rfl⟩ := (u .snd).le (by simpa [p.target] using h : x ∈ _)
    rw [Hom.map_graph] at g
    exact (mem_act _).2 ⟨_, (mem_prod.1 ((ball_prod 0).ge i)).1, by simpa using Lin.Map.mem_graph.1 g⟩

namespace Chart
variable (C : Chart n)

def weight : (Fin 2 → ℝ) →+ Fin 2 → ℝ := .mk' (fun w k => C.scale k * w (C.swap k)) fun _ _ => funext fun _ => mul_add ..

theorem div_eq (w) : C.div w = letI := C.datum; Divisor.std n (C.weight w) := rfl

omit [n.AtLeastTwo] in
theorem weight_mono : Monotone C.weight := fun _ _ h k => mul_le_mul_of_nonneg_left (h _) (C.scale_pos k).le

abbrev Reads (A : C.Pt → C.K.Sub κ) : Prop := letI := C.datum; Cover.Lengths.Reads C.Y A (value C.Y A)

abbrev HasFewSections (A : C.Pt → C.K.Sub κ) (D : Fin 2 → ℝ) (v e : ℝ) : Prop := letI := C.datum; Canonical.HasFewSections₂ C.Y ⊤ A (C.div D) v e

def span (θ : ℝ) (D E : Fin 2 → ℝ) (A : C.Pt → C.K.Sub κ) (S : C.K.Mod κ) : ℝ := letI := C.datum
  len (S ⊡ lat (germs C.Y (C.weight D) (C.weight E))) ((ball θ ⊔ sub (value C.Y A)).left _)

end Chart

variable (C) in
def allSites : Set Site := ⋃ p, (C p).sites

omit [n.AtLeastTwo] in
theorem countable_allSites : (allSites C).Countable := Set.countable_iUnion fun p => letI := (C p).datum; (C p).Y.countable

omit [n.AtLeastTwo] [Finite ι] in
theorem subset_allSites (p) : (C p).sites ⊆ allSites C := Set.subset_iUnion (C · |>.sites) p

variable (Q θ e) in
structure Stem where
  U : Set Site
  X : Q.F.Sub Unit
  A : Family C Unit
  μ : ℝ
  rational : Q.k X
  off : Disjoint (allSites C) U
  balanced (p) : Balanced (C p).mean U (Q.emb p X) (A p) μ θ e
  mem : Q.Mem A
  old (p) : (C p).mean.IsMeanExchangeable (A p)
  reads (p) : (C p).Reads (A p)

namespace Stem
variable (T : Stem Q θ e)

structure Solves (p : ι) (L : Set Site) (B : (C p).Pt → (C p).K.Sub κ) (I : (C p).Pt → (C p).K.Mod κ) (D E : Fin 2 → ℝ) (γ k l : ℝ) where
  ν : ℝ
  V : Set Site
  Z : (C p).Pt → (C p).K.Sub Unit
  Γ : (C p).K.Sub Unit
  S : (C p).K.Mod κ
  small : 0 < ν ∧ (2 * ν ≤ 1 ∧ k * ν ≤ 1) ∧ e ≤ γ ^ 2 ∧ e ≤ γ * ν
  sites : V.Countable ∧ Disjoint ((C p).sites ∪ T.U ∪ L) V ∧ (∀ y, On V (Z y)) ∧ On (V ∪ T.U) Γ ∧ Lies ((C p).sites ∪ T.U)ᶜ S
  reads : (C p).Reads Z
  exc_eq (y) : exc ⊤ (Z y) = ν
  corank : exc (Q.emb p T.X) Γ ≤ (1 + γ ^ 2) * ν * rk (Q.emb p T.X)
  box : ∀ᶠ y in (C p).mean.ae, Γ ≤ T.A p y ⊔ Z y
  le : S ≤ ball 0
  rk_le : rk (span S) ≤ k * ν
  inside : ((C p).mean fun y => len S (I y ⊔ sub ((Z y).pow _))) ≤ γ * θ * ν
  spans : ν * l ≤ (C p).span θ D E (fun y => B y ⊔ (Z y).pow _) S

set_option maxHeartbeats 600000 in
theorem exists_sections {B : Family C κ} {t : ∀ p, (C p).Pt → (C p).K.Map κ Unit} {I : ∀ p, (C p).Pt → (C p).K.Mod Unit} {q}
    (sol : T.Solves q L (B q) (fun y => (t q y).submodulePreimage (I q y)) D E γ k l) (cL : L.Countable) (dL : Disjoint (allSites C ∪ T.U) L) (mB : Q.Mem B) (rB : (C q).Reads (B q))
    (oB : ∀ p y, On L (B p y)) (ht : ∀ p y, (t p y).act (ball 0) ≤ ball 0 ∧ On L (t p y).graph ∧ ball θ ≤ I p y ∧ Lies L (I p y))
    (hI : Q.Lattice L θ η fun p y => (t p y).submodulePreimage (I p y)) (pη : 0 ≤ η) (g : 0 < γ) (g₁ : γ ≤ 1) (g' : 0 < γ') (pk : 0 ≤ k) (pc : 0 < c) (cη : 4 * c * η ≤ γ)
    (hk : k * T.μ ≤ Nat.card κ) (DE : D ≤ E) {v v'} (few : (C q).HasFewSections (T.A q) D v v') (hv : v + (C q).vol E * v' ≤ T.μ * (1 + γ') * (C q).vol D)
    (ker : ∀ p, ∃ G, exc ⊤ G ≤ ρ * rk T.X ∧ ((C p).mean fun y => exc G ((t p y).ker ⊔ (T.A p y).pow κ)) ≤ T.μ * ξ) :
    ∃ S : Q.F.Mod κ, Cover.Rational.Spanned Q.k S ∧ S ≤ ball 0 ∧ Lies (allSites C)ᶜ S ∧ rk (span S) ≤ k * T.μ ∧
      (∀ p, ((C p).mean fun y => len ((t p y).act (Q.mod p S)) (I p y ⊔ sub (T.A p y))) ≤ T.μ * θ * ((ρ + 1) / c + ξ + 2 * η)) ∧
      T.μ * (l - θ * (C q).vol E * (γ' * k + γ * (3 * k + 7 * c + 5)) - γ * θ) ≤ (1 + γ) * (C q).span θ D E (fun y => B q y ⊔ (T.A q y).pow κ) (Q.mod q S) := by
  let := (C q).datum
  obtain ⟨U, X, A, μ, kX, off, bal, mA, old, rA⟩ := T
  obtain ⟨ν, V, Z, Γ, S, ⟨pν, sν, e₁, e₂⟩, ⟨cV, dV, oZ, oΓ, oS⟩, rZ, eZ, corank, box, iS, rS, ins, spans⟩ := sol
  dsimp only at *
  have h := bal q
  obtain ⟨pμ, pθ, pX, -⟩ := h.pos
  rw [(Q.emb q).rk_eq] at pX
  have cA := countable_allSites (C := C); have sA : (C q).Y.sites ⊆ _ := subset_allSites q
  replace dV : Disjoint ((C q).Y.sites ∪ U ∪ L) V := dV
  have oA p := (bal p).on
  obtain ⟨N, R, sN, sR, cR, dR, oN, lN, wN, opt⟩ := hI.exists_best (T := X) (c := rk X * (c / μ)) (ε := rk X * (γ * θ * ν / 2)) mA kX cL h.countable (cA.union cV) (by sites) (by sites) oA
    (by simpa using h.on_space) (bal · |>.exc_eq) pμ pθ (by positivity) (by positivity)
  have iN : N ≤ ball 0 := by grw [lN, lat_le_ball, ball_pow]
  have iN' p : Q.mod p N ≤ ball 0 := by simpa using (Q.mod p).mono iN
  obtain ⟨φ, -, kφ, -, oφ, -, -, -, eφ⟩ := sN.exists_basis Q.ground κ (rk_le_card _) cA
  obtain ⟨W, sW, cW, oφ⟩ := On.exists_countable oφ
  have r := rB.sup (Reads.pow (ι := κ) (rA q))
  have oX := on_germs (C q).Y ((C q).weight D) ((C q).weight E)
  obtain ⟨G, X', kG, oG, rG, lX, wX, oX', hall⟩ := exists_hall_rational (v := k * μ) (ε := μ * γ * θ / 2) (Q.scales q) Q.ground.1 φ kφ (eφ.trans_le iN) ((cL.union h.countable).union cW) cA (by sites) sA
    (On.inr oφ) (show Lies _ (lat (germs (C q).Y ((C q).weight D) ((C q).weight E))) by sites) (r.on ((cL.union h.countable).union cW) (by sites)) (lat_le_ball _) pθ
    (by positivity) hk (by positivity) fun g S cS dS fix δ pδ => by
      obtain ⟨_, m, o, u, p, near⟩ := Q.flip (mB.sup (mA.pow κ)) cS (C q).Y.countable dS fix δ pδ
      obtain ⟨f, rfl, i⟩ := exists_unit_turn p u
      have e (Y : (C q).K.Sub κ) : turn (Q.emb q f.graph) Y = ((Q.emb q).onMap (diag κ f)).image Y := by
        rw [Hom.map_graph]; ext; simp [mem_turn, Lin.Map.mem_graph, funext_iff, diag_apply, Unique.forall_iff]
      refine ⟨diag κ f, on_diag m, by rw [← ball_pow, act_diag_eq, i], (((Reads.const ?_).relImage r).dist_eq (r.perm fun s m => fix s (Set.disjoint_right.1 dS m))).trans_le ?_⟩
      · exact on_onMap _ (on_diag o)
      · simpa only [e, Lin.Map.image] using near q
  have le : φ.act (lat G) ≤ N := eφ ▸ act_mono φ (lat_le_ball G)
  refine ⟨_, (Q.ground.lat kG).act kφ, le.trans iN, by sites, by grw [span_act, φ.rk_image_le, span_lat, rG], fun p => ?_, ?_⟩
  · obtain ⟨G, rG, near⟩ := ker p
    have j y := (hI.le p y).1
    have b {M} (m : M ≤ ball 0) : Bdd fun y => len M ((t p y).submodulePreimage (I p y) ⊔ sub ((A p y).pow κ)) := bdd_len θ (fun _ => m) fun y => le_sup_of_le_left (j y)
    have i : (lat (Q.emb p X)).pow κ ⊓ sub G ≤ ball 0 := by grw [inf_le_left, lat_le_ball, ball_pow]
    have a := (opt p).2 (_ ⊓ sub G) inf_le_left
    have a₁ := (C p).mean.mono (g := fun y => θ * exc G ((t p y).ker ⊔ (A p y).pow κ)) (fun y => by
      have := len_sub_le ((lat (Q.emb p X)).pow κ ⊓ sub G) ((t p y).submodulePreimage (I p y)) ((t p y).ker ⊔ (A p y).pow κ) G pθ.le (by grw [i]; simpa using j y)
      rwa [len_of_le (Z := _ ⊔ sub G) (by order), zero_add, Hom.map_sup, ← sup_assoc, ← preact_sub, sup_eq_left.2 (preact_mono (t p y) (by simp : sub ⊥ ≤ I p y))] at this) (b i)
    grw [a₁, Weight.const_mul, near, inf_sup_assoc_of_le _ (twist_le _ pθ.le), len_self_inf, sup_comm (sub G), len_sub_le _ _ G ⊤ pθ.le le_rfl, rG] at a
    refine ((C p).mean.mono (fun y => ?_) (bdd_len θ (fun y => by grw [le, iN', (ht p y).1]) fun y => le_sup_of_le_left (ht p y).2.2.1) (b (iN' p))).trans
      (le_of_mul_le_mul_left (a.trans ?_) (by positivity))
    · rw [len_preact_sup (L := L) _ (ht p y).1 (iN' p) (ht p y).2.2.1 (by sites) (ht p y).2.1 (ht p y).2.2.2, pow_unit]
      exact len_mono_left (by grw [le]) _ (torsion (by grw [iN', (ht p y).1]) (le_sup_of_le_left (ht p y).2.2.1))
    · simp; field_simp; nlinarith [sν.1]
  have := old q
  have dom := h.dominate (rA q) (by sites) (germs_le _) oX lX wX oX' (γ' := γ') (by
      grw [HasFewSections₂.len_le (u := (C q).weight D) few (rA q) pθ, mul_assoc θ, mul_assoc θ]; gcongr
      rwa [rk_germs _ ((C q).weight_mono DE)]) g' (R := R ∪ (C q).Y.sites) (N := Q.mod q N) (c := c) rB rZ cV (cR.union (C q).Y.countable)
    (by sites) (by sites) (by simp) oZ (by sites) oΓ oS ((Q.scales q).lies_mod.2 (by sites)) eZ box pν corank g g₁ sν e₁ e₂ iS (iN' q)
    (by simpa using (Q.scales q).mod_within_iff.2 wN) rS (fun y => let ⟨a, b, c, d⟩ := ht q y; ⟨a, by sites, c, by sites⟩) ins pc.le fun W oW rW M m => by
      have e y := len_preact_sup (L := L) (X := M) (A := A q y) _ (ht q y).1 (by grw [m, lat_le_ball, ball_pow]) (ht q y).2.2.1 (by sites) (ht q y).2.1 (ht q y).2.2.2
      grw [(opt q).1 W (by sites) M m, rW]
      simp only [e, pow_unit, (Q.emb q).rk_eq]; field_simp
      linear_combination ν * μ * θ * cη
  rw [Chart.span, (rB.sup (Reads.pow (ι := κ) rZ)).value_eq] at spans
  rw [Chart.span, r.value_eq]; rw [eφ] at hall
  have := mul_nonneg (mul_nonneg (mul_nonneg g.le pk) pμ.le) (len_nonneg (lat (germs (C q).Y ((C q).weight D) ((C q).weight E))) X')
  change μ * (l - θ * rk ((C q).Y.frame (.std n ((C q).weight E))) * _ - _) ≤ _
  exact le_of_mul_le_mul_left (by linear_combination dom + μ * spans + ν * (1 + γ) * hall + ν * this + ν * μ * γ * θ / 2 * g₁) pν

end Stem
end SteinbergForms.Canonical
