import Gln.GaussianModel.RankTwo.Points.Skew.Defs
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Sheaves.Subsystems
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Displacement.Basic

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv ValuedField Stable Finset

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {ι κ α : Type} [Finite ι] [Finite κ]
  [Finite α] {Q : Sample S f} {γ : Weight Q.P} {X : Ω.Sub ι} {T : Set Site}

namespace Skew

theorem exists_preimage {Y : Ω.Sub κ} {B : Ω.Sub Unit} (x : S.const X) (c : T.Countable) (b : On T B) (o : On Tᶜ (X.prod Y))
    (r : Nat.card ι - rk X ≤ Nat.card κ - rk Y) : ∃ R, S.const R ∧ R.relPreimage (Y ⊔ B.pow κ) = B.pow ι ⊔ X := by
  obtain ⟨C, k, -, e, g⟩ := S.rich.exists_general (Y := fun _ : Unit => Y) (fun _ => S.rich.swaps_iff_le_exchangeable.1 S.swaps trivial) S.const.top
    (sub_nonneg.2 (rk_le_card X)) (by rw [rk_top]; linarith [rk_nonneg Y])
  have z : C ⊓ Y = ⊥ := rk_eq_zero.1 <| by
    have := g ()
    rw [min_eq_left (by simpa [exc] using r), exc] at this; linarith [rk_sup_add_inf C Y]
  obtain ⟨φ, k', rfl, rfl⟩ := S.rich.exists_map x k (by linarith)
  have e : φ.preimage Y = φ.ker := le_antisymm (fun x m => by simpa using z.le ⟨show φ x ∈ φ.range by simp, Lin.Map.mem_preimage.1 m⟩) fun x m => by
    simp [show φ x = 0 by simpa using m]
  obtain ⟨g, u, o'⟩ := exists_perm_off c o φ.graph
  have ⟨u, v⟩ : perm g φ.ker = φ.ker ∧ perm g Y = Y :=
    ⟨by simpa using congrArg (Lin.Sub.map .fst) u, by simpa using congrArg (Lin.Sub.map .snd) u⟩
  obtain ⟨ψ, s⟩ : ∃ ψ : Ω.Map ι κ, ψ.graph = perm g φ.graph := ⟨(perm g).onMap φ, by simp⟩
  have y : On Tᶜ Y := by simpa using (On Tᶜ).map (f := .snd) o
  rw [← s] at o'
  refine ⟨ψ.graph, s ▸ S.const.perm_mem g k', (Anchored.preimage_sup_pow (f := ψ) (by sites) (by sites)).trans ?_⟩
  rw [sup_comm, ← u, ← e, Lin.Map.preimage, Lin.Map.preimage, Hom.map_relPreimage, v, s]

variable (S) in
theorem exists_spectator (c : T.Countable) (n : ℕ) : ∃ D : Ω.Sub Unit, S.const D ∧ On Tᶜ D ∧ rk D = 1 - (1 / 2) ^ n := by
  obtain ⟨D, d, -, -, r⟩ := S.rich.exists_between (ι := Unit) (t := 1 - (1 / 2) ^ n) S.const.bot S.const.top bot_le
    (by rw [rk_bot, sub_nonneg]; bound) (by simp)
  obtain ⟨g, -, o⟩ := exists_perm_off (ι := Unit) c (Class.top _) D
  exact ⟨_, S.const.perm_mem g d, o, by simpa using r⟩

variable (Q γ) in
def Good (X : Ω.Sub ι) : Prop := ∃ B, Q.Values γ (fnEmb S f X) B ∧ Rigid γ B

namespace Good

theorem relPreimage (x : Good Q γ X) {R : Ω.Sub (κ ⊕ ι)} (r : S.const R) : Good Q γ (R.relPreimage X) :=
  let ⟨_, v, h⟩ := x; ⟨_, by rw [Hom.map_relPreimage]; exact Tracks.preimage v (Q.values_of_const γ r), h.relPreimage _⟩

theorem sigma {X : α → Ω.Sub Unit} (x : Good Q γ (.sigma X)) {R : α → Ω.Sub (Unit ⊕ Unit)} (r : ∀ a, S.const (R a)) :
    Good Q γ (.sigma fun a => (R a).relPreimage (X a)) := by
  convert x.relPreimage (R := inter fun a => (R a).comap ((Mat.pull (Sigma.mk a)).prod (.pull (Sigma.mk a)))) (S.const.inter fun a => S.const.comap (r a))
  have (R : α → Ω.Sub ((Σ _ : α, Unit) ⊕ Σ _ : α, Unit)) (x y) : (inter R).Rel x y ↔ ∀ a, (R a).Rel x y := mem_inter
  ext x
  simp only [mem_relPreimage, Lin.Sub.mem_sigma, this, rel_comap_prod, Mat.pull_app]
  exact ⟨fun h => by choose y m r using h; exact ⟨fun i => y i.1 i.2, m, r⟩, fun ⟨y, m, r⟩ a => ⟨_, m a, r a⟩⟩

variable (h : Q.IsGeneric γ)
include h

theorem rigid_of_near {B} (v : Q.Values γ (fnEmb S f X) B) (k : ∀ ε > 0, ∃ Y, Good Q γ Y ∧ dist X Y < ε) : Rigid γ B :=
  have := h.isMean
  .of_near fun ε e => let ⟨_, ⟨A, a, r⟩, d⟩ := k ε e; ⟨A, r, (h.type.tendsto_dist v a).eventually_lt_const (by simpa using d)⟩

theorem rigid (x : Good Q γ X) {B} (v : Q.Values γ (fnEmb S f X) B) : Rigid γ B := rigid_of_near h v fun _ _ => ⟨X, x, by simpa⟩

theorem of_sup {D : Ω.Sub Unit} (x : Good Q γ (X ⊔ D.pow ι)) (c : T.Countable) (o : On T X) (k : S.const D) (d : On Tᶜ D) (n : rk D < 1) : Good Q γ X := by
  obtain ⟨B, -, v, o⟩ := h.exists_values_on (fnOver_mem S f X) ((fnEmb S f).on o)
  refine ⟨B, v, Rigid.of_sup (x.rigid h ?_) c o (f.on (S.const.toLin.on k d)) (by simpa [k])⟩
  rw [Hom.map_sup, Lax.map_pow, fnEmb_apply S f D, fnOver_const S f k, ← Lax.map_pow (Fun.const K).toLax]
  exact Tracks.sup v (Q.values_const γ _)

theorem block (x : ∀ n (u : Fin n → Member), Good Q γ (prodKer S u S.member)) (p : α → Perm Site) (m : α → Member) : Good Q γ (blockOf S.member p m) := by
  have := Fintype.ofFinite α
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let A (i) := perm (place S i) (S.member (m (e.symm i)))
  have o (i) : On (place S i '' S.sites) (A i) := On.image (S.on_member _) _
  have c : (⋃ i : Fin n, place S i '' S.sites).Countable := Set.countable_iUnion fun _ => S.countable.image _
  have l := Set.subset_iUnion fun i : Fin n => place S i '' S.sites
  have a := (On _).finsetSup (s := univ) fun i _ => On.mono (o i) (l i)
  obtain ⟨D, k, d, r⟩ := exists_spectator S c n
  have one : Good Q γ ((univ.sup A).pow (Σ _ : α, Unit)) := by
    obtain ⟨R, k', s⟩ := exists_preimage (X := D.pow (Σ _ : α, Unit)) (Y := (⊥ : Ω.Sub Unit)) (S.const.pow k) c a (by sites) <| by
      have : n * (2 ^ n : ℝ)⁻¹ ≤ 1 := mul_inv_le_one_of_le₀ (mod_cast n.lt_two_pow_self.le) (by positivity)
      simpa [r, Fintype.card_congr e, mul_sub]
    exact of_sup h (s ▸ .relPreimage (by simpa [prodKer] using x n (m ∘ e.symm)) k') c (by sites) k d (by simp [r])
  have (i : Fin n) : ∃ R, S.const R ∧ R.relPreimage (univ.sup A) = A i ⊔ D := by
    have := exists_preimage k (S.countable.image _) (o i) ((On _).prod (On.mono d (Set.compl_subset_compl.2 (l i)))
      (on_others S (notMem_erase i univ) fun j => S.on_member (m (e.symm j)))) <| sub_le_sub_left
        ((rk_mono (Finset.sup_mono (subset_univ _))).trans ((rk_prodKer S (m ∘ e.symm) S.on_member fun _ => S.rk_member).trans r.symm).le) _
    rw [← insert_erase (mem_univ i), sup_insert, sup_comm]; simpa using this
  choose R k' s using this
  have two : Good Q γ (.sigma fun a => A (e a)) := by
    have q (B : Ω.Sub Unit) : B.pow (Σ _ : α, Unit) = .sigma fun _ => B := by ext; simp [Sigma.forall, Unique.forall_iff]
    refine of_sup h ?_ c ((On _).sigma fun _ => On.mono (o _) (l _)) k d (by simp [r])
    rw [q] at one
    simpa only [q, s, sigma_sup] using Good.sigma one fun a => k' (e a)
  obtain ⟨B, -, v, -⟩ := h.exists_values (fnOver_mem S f (blockOf S.member p m))
  refine ⟨B, v, rigid_of_near h v fun ε pos => ?_⟩
  obtain ⟨δ, pos, l⟩ := exists_pos_mul_lt pos (Fintype.card α)
  choose Θ k _ _ d using fun a => S.swaps (p a * (place S (e a))⁻¹) ∅ Set.countable_empty (by simp) (X := A (e a)) trivial δ pos
  refine ⟨_, two.sigma fun a => S.const.relSymm (k a), l.trans_le' ?_⟩
  rw [dist_sigma, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun a _ => (d a).le.trans' (dist_comm _ _ |>.trans ?_).le
  rw [relPreimage_relSymm]; congr 1
  · exact (Anchored.Displacement.turn_eq_relImage _).symm
  · simp [A, ← perm_mul]

end Good
end Skew

theorem Sample.IsGeneric.irreducible (h : Q.IsGeneric γ)
    (k : ∀ s, ∀ k ≥ 0, ∀ Y ≤ ball 0, ball k ≤ Y → ∃ c, Tendsto (fun z => len Y (ball k ⊔ sub ((Q.plain s).kernel z))) γ.ae (𝓝 c)) : Q.Irreducible γ := by
  have := h.isMean
  have v {α : Type} [Finite α] (p : α → Perm Site) (m) : Q.Values γ (fnEmb S f (blockOf S.member p m)) fun z => blockOf (Q.value z) p m := by
    simp only [Lax.map_sigma, SitedFieldEmbedding.map_perm]; exact .sigma fun _ => .copy (Q.values_member γ _) _
  refine fun ι _ X B b => .of_near fun ε e => ?_
  obtain ⟨r, -, d⟩ := b ε e
  refine ⟨_, ?_, d⟩
  simp only [Expr.eval, ← relPreimage_relSymm]
  refine ((Skew.Good.block h (fun n u => ?_) (r.g · |>.1) (r.g · |>.2)).rigid h (v _ _)).relPreimage _
  have a : Q.Values γ (fnEmb S f (prodKer S u S.member)) fun z => prodKer S u (Q.value z) := by
    simp only [prodKer_eq, Hom.map_map]; exact (v _ _).map _
  have e : (sampledSystem₂ ⊤ fun z => prodKer S u (Q.value z)) = Q.plain (univ.1.map u) := by
    rw [sample_values_lemma2 S u Q.on_value, Sample.plain, Multiset.map_map]; rfl
  have : HasLim fun z => prodKer S u (Q.value z) := by unfold prodKer; infer_instance
  obtain ⟨g, -, s⟩ := Samp.exists_perm ⊤ fun z => prodKer S u (Q.value z)
  exact ⟨_, a, by simpa using (Rigid.of_lattices (h.lossless (a.copy g)) (by simpa only [← e, s, top_inf_eq] using k (univ.1.map u))).copy g⁻¹⟩

end RankTwoForms.Points
