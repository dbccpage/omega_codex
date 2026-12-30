import Gln.Motives.AbelianVarieties.Model.EmbeddedSystem
import Gln.Motives.AbelianVarieties.Flags.Events
import Gln.GaussianModel.FiniteCovers.Algebraicity.Systems.System
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory
open GaussianFoundations (Lin Constants On)
open GaussianFoundations.Motives (Aut)
open FiniteCoverTheory.Entropy (Gauss Model Reg Gates Lens)
open FiniteCoverTheory.Systems (Carries fresh exists_carries exists_apart)
open FiniteCoverTheory.Systems.Frame (generic)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsProd isEmb_smul exists_isProd)

def System.ofAlg (A : FiniteCoverTheory.Shtuka₂.System) : System where
  L := A.L
  map := A.map
  inl := A.inl
  chart := A.chart
  total_eq := A.total_eq
  exists_map := A.exists_map
  map_refl := A.map_refl
  map_trans := A.map_trans
  exists_inl := A.exists_inl
  map_inl := A.map_inl
  assoc := A.assoc
  unit := A.unit
  events {Ω _} _ _ _ q h := AbelianMotives.Flags.exists_events (q := A.chart q) (v := fun k => FiniteCoverTheory.Shtuka₂.ent (q k)) (A.total_eq Ω)
    (fun k => FiniteCoverTheory.Shtuka₂.ent_nonneg (q k)) (fun c c' => A.pair_chart' c c' h) fun c => A.law_chart c h
  chart_congr h k e := A.chart_congr h k e
  dist_read h k := A.dist_read h k
  move_chart e _ c h := A.move_chart e c h
  oplus_chart c c' h k := A.oplus_chart c c' h k

namespace Generic
variable {L : Lin} [GaussianFoundations.World L] {C : Constants L} (G : Gauss C) {Ω A : Type}

theorem sitesOf_subset (T : Set Reg) : G.sitesOf T ⊆ G.sites := Set.image_subset_range _ _

theorem countable_sitesOf (T : Set Reg) : (G.sitesOf T).Countable := G.countable_sites.mono (sitesOf_subset G T)

theorem on_sites_graph_automorphism (γ : Gates) : On G.sites (Aut.graph (G.gate γ)) := by
  obtain ⟨T, h⟩ : ∃ T : Finset Reg, FiniteCoverTheory.Entropy.ActsOn T γ.1 := γ.2
  exact GaussianFoundations.On.mono (G.on_gate h) (sitesOf_subset G T)

variable {G}

def sub : GaussianFoundations.Flag.Map ((generic L).Space G Ω) (L.Sub Unit) := .ofRk (·.1) (fun _ _ => id) rfl fun _ => rfl

variable [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A]

variable (G Ω) in
def base : Model G Ω := (Nonempty.intro (fresh G Ω 0)).some

theorem ev_smul_base (γ : Gates) (X : (generic L).Space G Ω) : (generic L).ev (γ • base G Ω) X = G.gate γ • sub X :=
  (generic L).ev_eq (fresh G Ω 0) γ X

theorem ev_base (X : (generic L).Space G Ω) : (generic L).ev (base G Ω) X = sub X := by
  have h := ev_smul_base 1 X
  rwa [one_smul, map_one, one_smul] at h

theorem exists_ev (M : Model G Ω) : ∃ γ : Gates, ∀ X, (generic L).ev M X = G.gate γ • sub X := by
  obtain ⟨γ, rfl⟩ := MulAction.exists_smul_eq Gates (base G Ω) M
  exact ⟨γ, ev_smul_base γ⟩

theorem exists_sub (M : Model G Ω) : ∃ γ : Gates, ∀ X, sub X = G.gate γ • (generic L).ev M X := by
  obtain ⟨γ, e⟩ := MulAction.exists_smul_eq Gates M (base G Ω)
  refine ⟨γ, fun X => ?_⟩
  rw [← ev_base, ← e]
  exact (generic L).ev_smul M γ X

theorem on_sub (X : (generic L).Space G Ω) : On G.sites (sub X) := by
  obtain ⟨T, h⟩ := exists_carries (base G Ω)
  rw [← ev_base]
  exact GaussianFoundations.On.mono ((generic L).on_ev h X) (sitesOf_subset G T)

theorem exists_push (l : Lens Ω A) : ∃ γ : Gates, ∀ X, sub ((generic L).push (G := G) l X) = G.gate γ • sub X := by
  obtain ⟨γ, h⟩ := exists_ev ((base G Ω).restrict l)
  exact ⟨γ, fun X => (ev_base _).symm.trans (((generic L).ev_push _ l X).trans (h X))⟩

variable (G Ω A) in
theorem exists_prod : ∃ φ ψ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit), IsProd φ ψ ∧
    (∀ X, sub ((generic L).push (G := G) (.fst : Lens (Ω × A) Ω) X) = φ (sub X)) ∧
      ∀ Y, sub ((generic L).push (G := G) (.snd : Lens (Ω × A) A) Y) = ψ (sub Y) := by
  obtain ⟨P, S, T, s, t, d⟩ := exists_apart G Ω A
  obtain ⟨φ, ψ, p, a, b⟩ := exists_isProd (W := L) (countable_sitesOf G S) (countable_sitesOf G T) d
  obtain ⟨γ, h⟩ := exists_sub P
  obtain ⟨δ, k⟩ := exists_ev (P.restrict .fst)
  obtain ⟨ε, m⟩ := exists_ev (P.restrict .snd)
  refine ⟨_, _, (isEmb_smul (G.gate γ)).isProd ((p.comp_left (isEmb_smul (G.gate δ))).comp_right (isEmb_smul (G.gate ε))),
    fun X => ?_, fun Y => ?_⟩
  · show _ = G.gate γ • φ (G.gate δ • sub X)
    rw [← k, a _ ((generic L).on_ev s X), h, (generic L).ev_push]
  · show _ = G.gate γ • ψ (G.gate ε • sub Y)
    rw [← m, b _ ((generic L).on_ev t Y), h, (generic L).ev_push]

theorem neutral_chart {ι : Type} [Finite ι] {q : ι → Setoid Ω} (h : IsChart q) (c : ι → ℝ) (t : ℝ) :
    GaussianFoundations.Neutral (sub ((generic L).chart G q c t)) := by
  have e : (generic L).ev (base G Ω) ((generic L).chart G q c t) = FiniteCoverTheory.Systems.bits (base G Ω) q (√(Real.log 2) • c) t :=
    congrArg (· t) ((generic L).ev_chart (base G Ω) h c)
  rw [← ev_base, e]
  exact FiniteCoverTheory.Systems.neutral_bits _ h _ t

omit [Finite Ω] [Nonempty Ω] in
theorem embed_sub : GaussianFoundations.Flag.Map.IsEmb (sub : GaussianFoundations.Flag.Map ((generic L).Space G Ω) (L.Sub Unit)) :=
  ⟨⟨fun _ => rfl⟩, fun _ _ => rfl⟩

omit [Finite Ω] [Nonempty Ω] in
theorem full {Y : L.Sub Unit} (a : ∀ σ τ : Aut L, (∀ X : (generic L).Space G Ω, σ • sub X = τ • sub X) → σ • Y = τ • Y)
    (b : ∀ (τ : Aut L) (T : Set GaussianFoundations.Site), T.Countable → (∀ X : (generic L).Space G Ω, On T (τ • sub X)) → On T (τ • Y)) :
    ∃ X : (generic L).Space G Ω, sub X = Y :=
  ⟨⟨Y, fun h γ => ⟨fun δ e => a (G.gate γ) (G.gate δ) fun X => (X.2 h γ).1 δ e,
    fun T k => b (G.gate γ) _ (countable_sitesOf G T) fun X => (X.2 h γ).2 T k⟩⟩, rfl⟩

end Generic

def insideGeneric {L : Lin} [GaussianFoundations.World L] {C : Constants L} (G : Gauss C) : (System.ofAlg ((generic L).system G)).In L where
  sub := Generic.sub (G := G)
  embed _ := Generic.embed_sub
  sites := G.sites
  countable := G.countable_sites
  on_sub := Generic.on_sub
  iso e :=
    have := Finite.of_equiv _ e
    have := e.symm.nonempty
    let ⟨γ, h⟩ := Generic.exists_push (G := G) (.ofEquiv e.symm)
    ⟨G.gate γ, Generic.on_sites_graph_automorphism G γ, h⟩
  prod Ω A _ _ _ _ :=
    let ⟨φ, ψ, p, a, b⟩ := Generic.exists_prod G Ω A
    ⟨φ, ψ, p, a, fun Y => (congrArg (Generic.sub (G := G)) (congrFun ((generic L).inr_eq G (Ω := Ω) (A := A)) Y)).trans (b Y)⟩
  clear c t h := GaussianFoundations.Flag.eheight_eq_zero.2 (Generic.neutral_chart h c t)
  full _ _ := Generic.full

theorem exists_system {L : Lin} [GaussianFoundations.World L] {C : Constants L} (G : FiniteCoverTheory.Entropy.Gauss C) :
    ∃ (S : System) (I : S.In L), I.sites = G.sites := ⟨_, insideGeneric G, rfl⟩

end ShtukaTheory
