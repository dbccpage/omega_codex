import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.GaussHullMultiplications
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.GeneralSectionMultiplication
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.PetridisInequality

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Filter Topology Complete.Frame

variable {K : Lin} [Tensor K] [ValuedField K] {P α : Type} (𝓢 : Surface K P) (𝒱 : Set (Space K P)) (L : Set ℝ) (X Z : Frame K P) (Y Y' : K.Mod Unit)
  (l l' e δ : ℝ)

structure Fills where
  F : Space K P
  (U R : K.Mod Unit)
  (t s : ℝ)
  le : Y ≤ X.lat
  lies : Lies X.sites Y
  le' : Y' ≤ Z.lat
  within : Z.lat ≲ Y'
  lies' : Lies Z.sites Y'
  mul_le : U * Y ≤ Y'
  base : X.Carries 𝓢 Z F U l l' t s δ
  carries : ∀ V ∈ 𝒱, (V • X).Carries 𝓢 (V • Z) F U l l' t s δ
  sharp : ∀ V ∈ 𝒱, ∀ Λ ∈ L, padHull 𝓢 V l Λ (X, Y) ≤ padHull 𝓢 V l' Λ (Z, Y') + e
  rel : R ≤ Y' ∧ Y' ≲ R ∧ Lies Z.sites R ∧ Z.share 𝓢.g (fun _ => l') R ≤ δ
  hall : ∀ R' ∈ Set.Icc R Y', Z.share 𝓢.g (fun _ => l') R' ≤ 6 * δ → ∀ J ≤ Y, Y ≲ J → Lies F.sitesᶜ J → Z.len Y' R' ≤ X.len Y J + Z.len (U * J) R' + e

variable {𝓢 𝒱 L X Z Y Y' l l' e δ} {V : Space K P} {J R : K.Mod Unit} {T : Set Site} {Λ ε : ℝ}

theorem len_sup_ball {n : ℝ} (h : Y ⊓ ball n ≤ J) (i : J ≤ Y) : len Y (J ⊔ ball n) = len Y J :=
  len_congr_right (by rw [inf_comm, sup_inf_assoc_of_le _ i, inf_comm, sup_of_le_left h, inf_of_le_right i])

namespace Fills
variable (f : Fills 𝓢 𝒱 L X Z Y Y' l l' e δ)

theorem cost_len_add_share_multiples_le (m : V ∈ 𝒱) (v : V.Valid) (d : Disjoint V.sites Z.sites) (r : R ∈ Set.Icc f.R Y') (o : Lies Z.sites R)
    (small : Z.share 𝓢.g (fun _ => l') R ≤ 6 * δ) (p : 0 ≤ Λ) : letI J := f.U * (V • X).rel 𝓢 l Λ (V.lat * Y) ⊔ V.lat * R
    J ≤ V.lat * Y' ∧ V.lat * Y' ≲ J ∧
      (V • Z).len (V.lat * Y') J + Λ * (V • Z).share 𝓢.g (fun _ => l') J ≤ padHull 𝓢 V l Λ (X, Y) + girth V * e + 7 * Λ * δ := by
  obtain ⟨F, U, R₀, t, s, i, y, i', _, y', mul, b, c, _, ⟨_, w, _⟩, hall⟩ := f
  specialize c V m; specialize hall R r small; obtain ⟨r₁, r₂⟩ := r; dsimp only at *
  have x := b.valid; have z := b.valid'; have n := c.valid'; have := b.lies; have := b.le; have := b.disjoint; have := v.lies
  have ⟨d₁, d₂⟩ := Set.disjoint_union_right.1 (b.sites_eq ▸ d)
  have top : V.lat * Y ≤ (V • X).lat := Space.mul_le_lat v x.1 d₂ le_rfl i v.lies y
  have top' : V.lat * Y' ≤ (V • Z).lat := Space.mul_le_lat v z.1 d le_rfl i' v.lies y'
  have ⟨j, u, _⟩ := c.valid.isLenMinimiser 𝓢 l Λ (V.lat * Y)
  have k : Lies (V.sites ∪ X.sites) _ := c.valid.lies_rel 𝓢 l Λ (Y := V.lat * Y) (Lies.mul (Lies.inl v.lies) (Lies.inr y))
  rw [padHull, c.valid.hull_eq_rel 𝓢 l Λ (V.lat * Y)]
  generalize (V • X).rel 𝓢 l Λ (V.lat * Y) = J at *
  have a : U * J ≤ V.lat * Y' := (by gcongr : _ ≤ U * (V.lat * Y)).trans (by rw [mul_left_comm]; gcongr)
  have a' : V.lat * R ≤ V.lat * Y' := by gcongr
  have w' : V.lat * Y' ≲ V.lat * R := Within.mul (.refl _) (by within)
  refine ⟨sup_le a a', by within, ?_⟩
  have share := n.share_sup_le 𝓢.g (fun _ => l') (U * J) (V.lat * R)
  rw [show (V • Z).share _ _ (V.lat * R) = _ from Space.share_mul_left v z.1 d _ _ (by sites)] at share
  suffices (V • Z).len (V.lat * Y') (U * J ⊔ V.lat * R) ≤ (V • X).len (V.lat * Y) J + girth V * e by
    linarith [mul_le_mul_of_nonneg_left (share.trans (add_le_add (c.share J (j.trans top) (by sites)) small)) p]
  have := x.κ_pos; have := z.κ_pos; have := x.rank_pos; have := z.rank_pos; have := v.rank_pos
  have pen : IsPencil F.sites U Y R := ⟨b.factor.countable, (Within.of_le mul).trans (by within), by sites, by sites⟩
  have lo : ValuedField.len Y' R - Z.κ * Z.rank * e ≤ hallLen F.sites U (Z.κ * Z.rank / (X.κ * X.rank)) Y R := pen.le_hallLen fun J a b c => by
    rw [sub_le_iff_le_add]; convert mul_le_mul_of_nonneg_left (hall J a b c) z.unit_pos.le using 1 <;> simp only [Frame.len, mul_eq_smul] <;> field_simp
  have hi := (pen.smul V.lat).hallLen_le (Z.κ * Z.rank / (X.κ * X.rank)) j u
  rw [pen.hallLen_smul _ V.lat, span_lat] at hi; simp only [smul_eq_mul] at hi
  have split := len_eq_of_le_left a (V.lat * R); rw [len_mul_right V.lat Y' R, fibreRank_lat] at split
  refine (div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left lo (rk_nonneg V.source)] :
    _ ≤ Z.κ * Z.rank / (X.κ * X.rank) * ValuedField.len (V.lat * Y) J + rk V.source * (Z.κ * Z.rank * e)) n.unit_pos.le).trans_eq ?_
  simp only [Frame.len, girth, κ_smul, toSpace_smul, Space.mul_rank]; field_simp

include f in
theorem padHull_le (m : V ∈ 𝒱) (v : V.Valid) (d : Disjoint V.sites Z.sites) (p : 0 ≤ Λ) :
    padHull 𝓢 V l' Λ (Z, Y') ≤ padHull 𝓢 V l Λ (X, Y) + girth V * e + 7 * Λ * δ :=
  have ⟨i, _, o, s⟩ := f.rel
  have ⟨a, w, h⟩ := f.cost_len_add_share_multiples_le m v d ⟨le_rfl, i⟩ o (by linarith [f.base.nonneg]) p
  ((f.carries V m).valid'.hull_le 𝓢 l' Λ _ _ w (.of_le (a.trans (Space.mul_le_lat v f.base.valid'.1 d le_rfl f.le' v.lies f.lies')))).trans h

def trivial (Λ : ℝ) : K.Mod Unit := f.U * X.rel 𝓢 l Λ Y ⊔ f.R

theorem trivial_spec (p : 0 ≤ Λ) (h : X.share 𝓢.g (fun _ => l) (X.rel 𝓢 l Λ Y) ≤ δ) :
    f.trivial Λ ≤ Y' ∧ Lies Z.sites (f.trivial Λ) ∧ Z.share 𝓢.g (fun _ => l') (f.trivial Λ) ≤ 3 * δ := by
  have b := f.base; have := f.le; have := f.le'; have := f.lies; have := b.lies; have := b.disjoint
  have ⟨i, _, o, s⟩ := f.rel; have j := (b.valid.isLenMinimiser 𝓢 l Λ Y).le; have := b.valid.lies_rel 𝓢 l Λ f.lies
  have a : f.U * X.rel 𝓢 l Λ Y ≤ Y' := le_trans (by gcongr) f.mul_le
  exact ⟨sup_le a i, Class.sup _ (by rw [b.sites_eq]; sites) o, (b.valid'.share_sup_le ..).trans (by linarith [b.share _ (j.trans f.le) (by sites)])⟩

variable [Countable α] {V : α → Space K P} {Λ : Option α → ℝ}

theorem alike_of_le {n : ℝ} {J : α → K.Mod Unit} (cT : T.Countable) (v : ∀ i, (V i).Valid ∧ (V i).sites ⊆ T) (d : Disjoint T Z.sites) (p : ∀ i, 0 ≤ Λ i)
    (r : R ∈ Set.Icc (f.trivial (Λ none)) Y') (o : Lies Z.sites R) (small : Z.share 𝓢.g (fun _ => l') R ≤ 6 * δ) (deep : Y' ⊓ ball n ≤ R)
    (j : ∀ i, J i ∈ Set.Icc (f.U * (V i • X).rel 𝓢 l (Λ (some i)) ((V i).lat * Y) ⊔ (V i).lat * R) ((V i).lat * Y')) (count : X.len Y (X.rel 𝓢 l (Λ none) Y) ≤ Z.len Y' R + ε)
    (counts : ∀ i, (V i • X).len ((V i).lat * Y) ((V i • X).rel 𝓢 l (Λ (some i)) ((V i).lat * Y)) ≤ (V i • Z).len ((V i).lat * Y') (J i) + ε) (pos : 0 < ε) (le : e ≤ ε) :
    FinModule.Alike T (4 * ε) (X.module 𝓢 V l Λ Y) ⟨Y', fun i => i.elim R (J · ⊔ R) ⊔ ball n, Z.κ * Z.rank⟩ := by
  obtain ⟨F, U, R₀, t, s, i, y, i', _, y', mul, b, _, _, ⟨_, w, _⟩, hall⟩ := f
  obtain ⟨⟨r₀, r₁⟩, r₂⟩ := r.imp_left sup_le_iff.1; dsimp only at *; clear r
  have x := b.valid; have z := b.valid'; have := b.lies; have := b.le; have := b.disjoint; have := 𝓢.g.nonempty; have := p none
  have ⟨d₁, d₂⟩ := Set.disjoint_union_right.1 (b.sites_eq ▸ d)
  have ⟨j₀, w₀, _⟩ := x.isLenMinimiser 𝓢 l (Λ none) Y; have o₀ := x.lies_rel 𝓢 l (Λ none) y
  have pad (i) : letI J := (V i • X).rel 𝓢 l (Λ (some i)) ((V i).lat * Y); J ≤ (V i).lat * Y ∧ (V i).lat * Y ≲ J ∧ Lies (T ∪ X.sites) J ∧ On T (V i).source :=
    have ⟨v, s⟩ := v i; have n := x.smul v (d₂.mono_left s)
    have top : _ ≲ (V i • X).lat := .of_le (Space.mul_le_lat v x.1 (d₂.mono_left s) le_rfl ‹Y ≤ _› v.lies y)
    have m := n.isLenMinimiser 𝓢 l _ _ top (p (some i))
    ⟨m.le, m.within, Lies.mono (n.lies_rel 𝓢 l _ (Lies.mul (Lies.inl v.lies) (Lies.inr y)) top (p _)) (Set.union_subset_union_left _ s), On.mono v.source_on s⟩
  have sub' (i) : J i ≤ Y' := (j i).2.trans (smul_le_self (lat_le_ball _) (by sites [(pad i).2.2.2]))
  refine FinModule.alike_of_mul none cT b.factor.countable d₁ b.lies (by within) ⟨Lies.compl y b.disjoint, ?_⟩ (Lies.compl y d₂) (Lies.compl y' d)
    (by dsimp only [Option.elim]; sites) x.unit_pos z.unit_pos (by rintro (_ | i) <;> simp [le_sup_of_le_left]) mul ?_ ?_ (by dsimp only [Option.elim]; within)
    (by dsimp only [Option.elim]; within) (by dsimp only [module]; within) (fun J a (u : Y ≲ J) k => ?_) ?_ pos
  · rintro (_ | i) <;> dsimp only [module, Option.elim]; exacts [by sites, by sites [(pad i).2.2.1]]
  · rintro (_ | i) <;> dsimp only [module, Option.elim] <;> apply le_sup_of_le_left
    · exact r₀
    have := (pad i).2.2.1; rw [mul_sup_eq]; exact sup_le_sup (le_sup_left.trans (j i).1) r₀
  · rintro (_ | i); exact ⟨j₀, w₀⟩
    exact ⟨sup_le ((pad i).1.trans (smul_le_self (lat_le_ball _) (by sites [(pad i).2.2.2]))) j₀, w₀.trans (.of_le le_sup_right)⟩
  · replace a : J ≤ Y := a
    have c : U * J ≤ Y' := le_trans (by gcongr) mul
    have : ValuedField.len (U * J) (R ⊔ ball n) = ValuedField.len (U * J) R := by
      rw [← len_inf_of_le c, sup_inf_assoc_of_le _ r₂, inf_comm, sup_of_le_left deep]
    dsimp only [Option.elim]; rw [len_sup_ball deep r₂, this]
    exact (hall R ⟨r₁, r₂⟩ small J a u k).trans (add_le_add le_rfl le)
  rintro (_ | i) <;> dsimp only [module, Option.elim]
  · rwa [len_sup_ball deep r₂]
  obtain ⟨a, u, -, _⟩ := pad i
  rw [len_sup_ball (le_sup_of_le_right deep) (sup_le (sub' i) r₂), len_sup_pad a w₀, len_sup_pad (j i).2 (by within), sup_of_le_left (le_sup_right.trans (j i).1)]
  have := x.κ_pos; have := z.κ_pos; have := x.rank_pos; have := z.rank_pos; have ρ := (v i).1.rank_pos
  grw [len_mono_right _ le_sup_left u]
  have h := add_le_add (mul_le_mul_of_nonneg_left count (sub_nonneg.2 (rk_le_one (V i).source))) (mul_le_mul_of_nonneg_left (counts i) ρ.le)
  simp only [Frame.len, κ_smul, toSpace_smul, Space.mul_rank, mul_left_comm _ (V i).rank, mul_add, ← mul_div_assoc, mul_div_mul_left _ _ ρ.ne'] at h
  rw [add_div, add_div]; linarith [mul_le_mul_of_nonneg_right (rank_le_source (v i).1) pos.le]

include f in
theorem alike {X₂ : Frame K P} {Y₂ l₂} {d : α → ℝ} (g : Fills 𝓢 𝒱 L X₂ Z Y₂ Y' l₂ l' e δ) (cT : T.Countable) (v : ∀ i, (V i).Valid ∧ (V i).sites ⊆ T)
    (m : ∀ i, V i ∈ 𝒱) (one : 1 ∈ 𝒱) (dT : Disjoint T Z.sites) (hd : ∀ i, d i ∈ Set.Ioc 0 (Λ (some i))) (mid : ∀ i, Λ i ∈ L) (pΛ : ∀ i, 0 ≤ Λ i)
    (s₁ : X.share 𝓢.g (fun _ => l) (X.rel 𝓢 l (Λ none) Y) ≤ δ) (s₂ : X₂.share 𝓢.g (fun _ => l₂) (X₂.rel 𝓢 l₂ (Λ none) Y₂) ≤ δ) (pos : 0 < ε) (le : e + 6 * (Λ none) * δ ≤ ε)
    (gap : ∀ i, letI H c := padHull 𝓢 (V i) l' c (Z, Y')
      Λ (some i) * (2 * H (Λ (some i)) - H (Λ (some i) - d i) - H (Λ (some i) + d i) + 3 * (girth (V i) + 1) * e + 28 * Λ (some i) * δ) ≤ d i * (ε - e)) :
    FinModule.Alike T (4 * ε + 4 * ε) (X.module 𝓢 V l Λ Y) (X₂.module 𝓢 V l₂ Λ Y₂) := by
  have p := pΛ none; have z := f.base.valid'; have δ0 := f.base.nonneg; have := f.le'
  obtain ⟨a, o, s⟩ := f.trivial_spec p s₁; obtain ⟨a', o', s'⟩ := g.trivial_spec p s₂
  obtain ⟨R, r, r', i, o, small⟩ : ∃ R, f.trivial (Λ none) ≤ R ∧ g.trivial (Λ none) ≤ R ∧ R ≤ Y' ∧ Lies Z.sites R ∧ Z.share 𝓢.g (fun _ => l') R ≤ 6 * δ :=
    ⟨_, le_sup_left, le_sup_right, sup_le a a', Class.sup _ o o', (z.share_sup_le ..).trans (by linarith)⟩
  have w : Y' ≲ R := f.rel.2.1.trans (.of_le (le_sup_right.trans r))
  obtain ⟨n, deep⟩ : ∃ n, Y' ⊓ ball n ≤ R := (f.within.trans w).imp fun n h => le_trans (by rw [twist_lat]; exact inf_le_inf_right _ (f.le'.trans inf_le_left)) h
  have dV (i) := dT.mono_left (v i).2
  have each (k : α) : ∃ J ≤ (V k).lat * Y', (f.U * (V k • X).rel 𝓢 l (Λ (some k)) ((V k).lat * Y) ⊔ (V k).lat * R ≤ J ∧ g.U * (V k • X₂).rel 𝓢 l₂ (Λ (some k)) ((V k).lat * Y₂) ⊔ (V k).lat * R ≤ J) ∧
      ∀ {X Y l}, Fills 𝓢 𝒱 L X Z Y Y' l l' e δ → (V k • X).len ((V k).lat * Y) ((V k • X).rel 𝓢 l (Λ (some k)) ((V k).lat * Y)) ≤ (V k • Z).len ((V k).lat * Y') J + ε := by
    have ⟨d0, dl⟩ := hd k; have p := pΛ (some k)
    obtain ⟨a, u, h⟩ := f.cost_len_add_share_multiples_le (m k) (v k).1 (dV k) ⟨le_sup_right.trans r, i⟩ o small p
    obtain ⟨a', u', h'⟩ := g.cost_len_add_share_multiples_le (m k) (v k).1 (dV k) ⟨le_sup_right.trans r', i⟩ o small p
    generalize f.U * (V k • X).rel 𝓢 l (Λ (some k)) ((V k).lat * Y) ⊔ (V k).lat * R = A at *; generalize g.U * (V k • X₂).rel 𝓢 l₂ (Λ (some k)) ((V k).lat * Y₂) ⊔ (V k).lat * R = B at *
    have n := z.smul (v k).1 (dV k)
    have top : (V k).lat * Y' ≤ (V k • Z).lat := Space.mul_le_lat (v k).1 z.1 (dV k) le_rfl f.le' (v k).1.lies f.lies'
    have cost : (V k • Z).len ((V k).lat * Y') (A ⊔ B) + (Λ (some k)) * (V k • Z).share 𝓢.g (fun _ => l') (A ⊔ B) ≤ padHull 𝓢 (V k) l' (Λ (some k)) (Z, Y') + 2 * (girth (V k) + 1) * e + 14 * (Λ (some k)) * δ := by
      linarith [n.len_submodular ((V k).lat * Y') A B, mul_le_mul_of_nonneg_left (n.share_submodular 𝓢.g (fun _ => l') A B) p,
        n.hull_le 𝓢 l' (Λ (some k)) ((V k).lat * Y') (A ⊓ B), f.sharp _ (m k) _ (mid (some k)), g.sharp _ (m k) _ (mid (some k))]
    have at₁ := n.hull_le 𝓢 l' (Λ (some k)) ((V k).lat * Y') (A ⊔ B); have at₂ := n.hull_le 𝓢 l' ((Λ (some k)) - d k) ((V k).lat * Y') (A ⊔ B) (p := sub_nonneg.2 dl)
    refine ⟨A ⊔ B, sup_le a a', ⟨le_sup_left, le_sup_right⟩, fun {X Y l} f => le_of_mul_le_mul_left ?_ d0⟩
    have x := (f.carries _ (m k)).valid
    have top : (V k).lat * Y ≤ (V k • X).lat :=
      Space.mul_le_lat (v k).1 f.base.valid.1 (Set.disjoint_union_right.1 (f.base.sites_eq ▸ dV k)).2 le_rfl f.le (v k).1.lies f.lies
    have slope := x.mul_share_rel_le 𝓢 l (Λ (some k)) ((Λ (some k)) + d k) ((V k).lat * Y)
    have up := f.padHull_le (m k) (v k).1 (dV k) (add_nonneg p d0.le); have sharp := f.sharp _ (m k) _ (mid (some k)); have gap := gap k
    dsimp only [padHull] at up sharp gap cost
    linear_combination gap + (Λ (some k)) * (slope + up + sharp + cost + at₂) + d k * (at₁ + sharp - x.hull_eq_rel 𝓢 l (Λ (some k)) ((V k).lat * Y)) + 7 * Λ (some k) * δ * dl
  choose J j above counts using each
  have count {X Y l} (f : Fills 𝓢 𝒱 L X Z Y Y' l l' e δ) : X.len Y (X.rel 𝓢 l (Λ none) Y) ≤ Z.len Y' R + ε := by
    have x := f.base.valid; have := f.le; have := (x.isLenMinimiser 𝓢 l (Λ none) Y).le
    have sharp := f.sharp _ one _ (mid none); rw [padHull_one, padHull_one] at sharp
    linarith [x.hull_eq_rel 𝓢 l (Λ none) Y, mul_nonneg p (x.share_nonneg 𝓢.g (fun _ => l) (X.rel 𝓢 l (Λ none) Y)), z.hull_le 𝓢 l' (Λ none) Y' R, mul_le_mul_of_nonneg_left small p]
  have le' : e ≤ ε := le.trans' (le_add_of_nonneg_right (by positivity))
  exact (f.alike_of_le cT v dT pΛ ⟨r, i⟩ o small deep (fun k => ⟨(above k).1, j k⟩) (count f) (counts · f) pos le').trans
    (g.alike_of_le cT v dT pΛ ⟨r', i⟩ o small deep (fun k => ⟨(above k).2, j k⟩) (count g) (counts · g) pos le').symm cT

end Fills
end RankTwoForms.Heights.Complete
