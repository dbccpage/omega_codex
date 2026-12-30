import Gln.GaussianModel.RankTwo.Descent.DirectImage.PureBoxTests
import Gln.GaussianModel.RankTwo.Descent.Frames.GenericSurface
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.StableAbsorption

namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Filter
set_option linter.unusedSectionVars false

section
variable {L : Lin} [Tensor L] {Θ : L.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) (X : L.Sub Unit)

theorem turnEmb_relPreimage : turnEmb p (Θ.relPreimage X) = X := by
  ext y
  simp only [turnEmb_apply, mem_turn, mem_relPreimage, Unique.forall_iff]
  exact ⟨fun ⟨_, ⟨_, m, r⟩, s⟩ => (p.packs.eq_iff (y' := y) r s).1 rfl ▸ m, fun m => (p.packs.target y).imp fun _ r => ⟨⟨y, m, r⟩, r⟩⟩

theorem relPreimage_turnEmb : Θ.relPreimage (turnEmb p X) = X := (turnEmb p).eq_iff.1 (turnEmb_relPreimage p _)

private theorem on_prod {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {Y : L.Sub κ} {T} : On T (X.prod Y) ↔ On T X ∧ On T Y :=
  ⟨fun h => ⟨by simpa using Class.map _ (f := .fst) h, by simpa using Class.map _ (f := .snd) h⟩, fun h => Class.prod _ h.1 h.2⟩

end

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {Y : Presented k S} {f : SitedFieldEmbedding S.const.lin k}

section
variable {T₀ T₂ T R : Set Site} {t : Finset (Sys Ω)} {τ a' ε θ γ δ c e e' : ℝ} {D : ThickenedDiagonal S T₀ t τ a' ε} {A B A₀ Q : Ω.Sub Unit} {K : (Fun k).Sub Unit}
  {Θ : Ω.Sub (Unit ⊕ Unit)} {P} {C : Core D Y f P T₂ A₀ c γ θ}

private theorem obeys_preimage (h : Obeys Y f K A δ) (p : IsPacking Θ) (m : S.const Θ) (o : On Y.sitesᶜ Θ) : Obeys Y f ((up f Θ).relPreimage K) (Θ.relPreimage A) δ := by
  obtain ⟨Θ, rfl⟩ : ∃ X, S.const.incl X = Θ := ⟨_, SubField.incl_toLin m⟩
  obtain ⟨K, rfl, h⟩ := h
  exact ⟨(f Θ).relPreimage K, by simp [up], fun M => M.preimage_const (h M) (S.const.incl.on_iff.1 o)
    (S.const.incl.eq_iff.1 (by simpa [relPreimage_bot] using relPreimage_turnEmb p ⊥))⟩

private theorem rel_perm (h : D.Rel Y f K A δ) {g : Equiv.Perm Site} (x : ∀ s ∈ T, g s = s) (s : Y.sites ∪ D.T ∪ D.T' ⊆ T) (a : On T A) : D.Rel Y f (perm g K) A δ := fun l => by
  obtain ⟨J, q, h⟩ := h l
  refine ⟨perm g J, ?_, fun M => On.fixed (X := D.B l ⊔ A) (by placed [D.on_B l]) x ▸ M.perm (h M) fun _ m => x _ (s (by simp [m]))⟩
  rw [SitedFieldEmbedding.map_perm, q, Hom.map_inf, On.fixed (X := up f (D.N' l)) (by placed [D.on_N' l]) x]

private theorem rel_inf (h : D.Rel Y f K A δ) (s₀ : Y.sites ⊆ T₀) (s : Y.sites ∪ D.T ∪ D.T' ⊆ T) (j : On T K) (a : On (T \ Y.sites) A) (m : S.const Q) (q : On Tᶜ Q) :
    D.Rel Y f (K ⊓ up f Q) (Q ⊓ A) (δ * rk Q) := fun l => by
  obtain ⟨_, _, -, -, -, -, _⟩ := D.facts l
  obtain ⟨C, e⟩ : ∃ X, S.const.incl X = Q := ⟨_, SubField.incl_toLin m⟩
  obtain ⟨J, r, h⟩ := (h l).mul (T := Tᶜ) (B := ⊥) (by placed) (by placed [D.on_N' l]) (by placed) m q (by simp)
  refine ⟨J, r.trans (inf_right_comm ..), fun M => M.mono (M.inf_const (C := C) (h M) (S.const.incl.on_iff.1 (by rw [e]; placed)))
    (le_inf le_rfl ((Fun.const k).le_iff.1 (by rw [← up_incl, e, r]; order))) (by placed) ?_⟩
  rw [e, sup_bot_eq, isProduct_inf.sup (show Indep (D.B l) Q by placed) (show Indep A Q by placed), excess_eq_zero₂.2 (show D.B l ⊓ Q ⊔ A ⊓ Q ≤ D.B l ⊔ Q ⊓ A by order)]
  simp [exc, mul_right_comm]

theorem Core.Holds.turn (h : C.Holds R A e) (p : IsPacking Θ) (m : S.const Θ) (o : On (Y.sites ∪ C.T ∪ D.T ∪ D.T' ∪ T₂ ∪ R)ᶜ Θ) : C.Holds R (turnEmb p A) e := by
  intro K δ δ0 kK lK oK rel
  obtain ⟨-, _, -, -, -, _⟩ := C.facts
  have q : IsPacking (up f Θ) := p.hom _
  have k : consts k (up f Θ) := (SitedFieldEmbedding.range_apply _).2 ⟨f (S.const.toLin Θ), by simp [up, S.toFun_const m]⟩
  have key := h ((up f Θ).relPreimage K) δ δ0 (Class.relPreimage _ k kK) ((turnEmb q).le_iff.1 (by rwa [turnEmb_relPreimage, turnEmb_of_indep q (by placed [D.on_N])]))
    (Class.relPreimage _ (by placed) oK) fun l => by
      convert obeys_preimage (rel l) p m (by placed) using 1
      · refine (turnEmb q).eq_iff.1 ?_
        rw [Hom.map_inf, turnEmb_relPreimage, turnEmb_relPreimage, turnEmb_of_indep q (by placed [D.on_N' l])]
      · refine (turnEmb p).eq_iff.1 ?_
        rw [Hom.map_sup, turnEmb_relPreimage, turnEmb_of_indep (X := D.B l) p (by placed [D.on_B l])]
  rwa [← (turnEmb q).excess_hom_eq, turnEmb_relPreimage, Hom.map_sup, turnEmb_of_indep (X := C.ker) q (by placed), turnEmb_apply, ← map_turn, ← turnEmb_apply p] at key

theorem Core.Holds.cancel (h : C.Holds R A e) (θ1 : 3 * θ ≤ 1) (s : Y.sites ⊆ T₀) (ct : T.Countable) (sub : Y.sites ∪ C.T ∪ D.T ∪ D.T' ∪ T₂ ∪ R ⊆ T)
    (a : On (Y.sites ∪ C.T ∪ D.T ∪ D.T' ∪ T₂)ᶜ A) (b : On (T \ (Y.sites ∪ C.T ∪ D.T ∪ D.T' ∪ T₂)) B) (m : S.const Q) (q : On Tᶜ Q) (pos : 0 < rk Q)
    (le : e + 2 * dist (Q ⊓ A) (Q ⊓ B) ≤ e' * rk Q) : C.Holds R B e' := by
  intro K δ δ0 kK lK oK rel
  obtain ⟨-, _, -, -, -, _⟩ := C.facts
  have := D.on_N
  obtain ⟨W, _, cw, _⟩ : ∃ W ⊆ Tᶜ, W.Countable ∧ On W Q := q.imp fun W ⟨s, c, f⟩ => ⟨s, c, W, subset_rfl, c, f⟩
  obtain ⟨g, W', x, -, _, _, j⟩ := exists_perm_fresh ct cw K
  rw [← (perm g).excess_hom_eq, On.fixed (X := C.ker ⊔ up f B) (by placed) x]
  rw [← (perm g).le_iff, On.fixed (X := C.U ⊓ up f D.N) (by placed) x] at lK
  replace oK : On (R ∪ D.T')ᶜ (perm g K) := on_perm.2 (On.mono oK fun u n (i : g u ∈ R ∪ D.T') => n (g.injective (x (g u) (sub (by grind))) ▸ i))
  replace rel := rel_inf (rel_perm rel x (by placed) (by placed)) s (by placed) j (by placed) m (by placed)
  replace kK := (consts k).perm_mem g kK
  generalize perm g K = K at *
  have h₁ := h (K ⊓ up f Q) _ (add_nonneg (mul_nonneg δ0 pos.le) (exc_nonneg ..)) (Class.inf _ kK (up_mem f m)) (inf_le_left.trans lK) (by placed)
    (rel.move (by order) s (by placed) (by placed))
  have h₂ := excess_kernel_inf_sup (S := (Y.sites ∪ C.T ∪ D.T ∪ D.T' ∪ T₂)ᶜ) (N := up f Q) (A := up f A) (A' := up f B) (M := C.U ⊓ up f D.N) (B := C.ker)
    (by placed) (by placed) (by placed) (by placed) (by placed)
  have h₃ := excess_triangle₄ (K ⊓ up f Q) (up f Q ⊓ (C.U ⊓ up f D.N) ⊓ (C.ker ⊔ up f A)) (C.ker ⊔ up f B)
  rw [sup_comm, sup_comm (up f B), ← Hom.map_inf, Emb.excess_hom_eq] at h₂
  rw [excess_inf_right_of_le₂ (by order), h₂, excess_inf_eq_mul_rk₂ j (by placed) (by placed), Emb.rk_eq] at h₃
  have p := mul_nonneg (D.expect_pos Y).le (sub_nonneg.2 (rk_le_one A₀))
  have r : exc _ C.ker ≤ 2 * _ := C.rank.trans (mul_le_mul_of_nonneg_right (by linarith) p)
  rw [dist_inf_eq] at le
  exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left r (exc_nonneg (Q ⊓ A) B), mul_le_mul_of_nonneg_right le p, mul_nonneg (exc_nonneg (Q ⊓ B) A) p]) pos

end

theorem exists_embedding {d ε : ℝ} {B : Ω.Sub Unit} (deg : Y.HasDegree f d) (b : rk B < 1) (e : 0 < ε) :
    ∃ i, (Y.sys i).Over S.const ⊤ ∧ Sys.Embeds S.const ε (sys ⊤ B) (Y.sys i) := by
  obtain ⟨η, p, h⟩ := exists_embeds_small e
  obtain ⟨z, z1, tilt⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun i => (S.height i).eventually_tilt_lt (sys ⊤ B) p)).exists
  obtain ⟨t, δ, p, h⟩ := S.eventually_pads.1 (h S.variety (one_pos.trans_le z1) (by simpa [exc]) fun i => (tilt i).le)
  obtain ⟨i, κ, o, -⟩ := deg z z1 t δ p
  exact ⟨i, o.box.elim fun _ ⟨b, e⟩ => e ▸ .prod fun i _ => b.over i, h _ _ o⟩

theorem exists_kernels {d : ℝ} {R₀ : Set Site} (deg : Y.HasDegree f d) (c : R₀.Countable) : ∃ A : ℕ → Ω.Sub Unit, (∀ i, rk (A i) < 1 ∧ On R₀ᶜ (A i)) ∧
    ∀ N B : Ω.Sub Unit, ∀ δ > 0, ∃ i, ∃ e > 0, ∀ {P T₀ t τ a' ε T₂ A₀ c γ θ R} {T : Set Site} {D : ThickenedDiagonal S T₀ t τ a' ε} (C : Core D Y f P T₂ A₀ c γ θ),
      3 * θ ≤ 1 → Y.sites ⊆ T₀ → T.Countable → Y.sites ∪ C.T ∪ D.T ∪ D.T' ∪ T₂ ∪ R ⊆ T → On Tᶜ (A i) → ∀ V, On (T \ (Y.sites ∪ C.T ∪ D.T ∪ D.T' ∪ T₂)) V →
        C.Holds R (A i ⊔ V) (e * (1 - rk V)) → ∃ g, On Tᶜ (perm g N) ∧ On Tᶜ (perm g B) ∧ C.Holds R (perm g B ⊔ V) (δ * (1 - rk V)) := by
  classical
  choose M A U _ off _ on eq using fun i => (if (Y.sys i).Over S.const ⊤ then Y.sys i else 1).exists_off c
  refine ⟨A, fun i => ⟨?_, by placed [on i, off i]⟩, fun N B δ δ0 => ?_⟩
  · have h : 0 < (sys (M i) (A i)).rank := by rw [eq]; split_ifs with h; exacts [h.pos, by simp]
    rw [Sys.rank_sys, exc] at h
    linarith [rk_le_one (M i ⊔ A i)]
  obtain b | b := le_or_gt 1 (rk B)
  · obtain rfl : B = ⊤ := top_le_iff.1 (excess_eq_zero₂.1 (by simp [exc, b.antisymm' (rk_le_one B)]))
    refine ⟨0, 1, one_pos, fun {_ _ _ _ _ _ _ A₀ _ _ _ _ _ D} C _ _ ct _ a V _ _ => (exists_perm_off ct a N).imp fun g h => ⟨h.2, by simp, fun K _ p _ _ _ _ => ?_⟩⟩
    have := sub_nonneg.2 (rk_le_one V); have := sub_nonneg.2 (rk_le_one A₀); have := D.expect_pos Y
    rw [excess_eq_zero₂.2 (by simp)]
    positivity
  obtain ⟨η, e0, e1, e2⟩ : ∃ η > 0, η ≤ δ / 8 ∧ η ≤ 1 / 4 := ⟨min (δ / 8) (1 / 4), by positivity, by simp, by simp⟩
  obtain ⟨i, o, emb⟩ := exists_embedding deg b e0
  rw [← (eq i).trans (ite_eq_left o)] at emb
  obtain ⟨_, _, copy, ⟨E⟩⟩ := emb.exists_left Set.countable_empty (by simp) (by simp)
  obtain ⟨g₁, rfl, rfl⟩ := sys_eq_iff.1 copy.symm
  have near : dist (E.Q ⊓ turn E.Θ (A i)) (E.Q ⊓ perm g₁ B) ≤ δ / 4 * rk E.Q := by
    have r := neg_le_of_abs_le E.abs_rank_sub
    have p := mul_nonneg (exc_nonneg (M i) (A i)) E.pos.2.le
    have l : exc (perm g₁ ⊤) (perm g₁ B) ≤ 1 := by simp [exc, rk_nonneg]
    have : exc (M i) (A i) * rk E.Q' ≤ 2 * rk E.Q := by nlinarith [E.pos.1]
    exact le_of_eq_of_le (by simp [dist_comm]) (E.near.trans (by nlinarith))
  obtain ⟨Q, Θ, p, kq, kt, q0, indep, near⟩ : ∃ Q Θ, IsPacking Θ ∧ S.const Q ∧ S.const Θ ∧ 0 < rk Q ∧ Indep (perm g₁ B) Q ∧
    dist (Q ⊓ turn Θ (A i)) (Q ⊓ perm g₁ B) ≤ δ / 4 * rk Q := ⟨_, _, E.packing, E.const.1, E.const.2.2, E.pos.1, E.indep.2.1, near⟩
  refine ⟨i, δ / 2 * rk Q, by positivity, fun {_ _ _ _ _ _ _ _ _ _ _ _ T D} C θ1 s ct sub a V v h => ?_⟩
  obtain ⟨g, x, o⟩ := exists_perm_off ct a (((perm g₁ N).prod (perm g₁ B)).prod (Q.prod Θ))
  obtain ⟨⟨n, b⟩, q, t⟩ : (On Tᶜ (perm g (perm g₁ N)) ∧ On Tᶜ (perm g (perm g₁ B))) ∧ On Tᶜ (perm g Q) ∧ On Tᶜ (perm g Θ) := by simpa [on_prod] using o
  rw [← (perm g).dist_eq, Hom.map_inf, Hom.map_inf, map_turn, x, ← turnEmb_apply (p.perm g)] at near
  replace h := h.turn (p.perm g) (S.const.perm_mem g kt) (by placed)
  rw [Hom.map_sup, turnEmb_of_indep (X := V) _ (by placed)] at h
  replace a : On Tᶜ (turnEmb (p.perm g) (A i)) := by rw [turnEmb_apply]; exact Class.pack _ (Class.packAlong _ t) (Class.left _ a)
  obtain ⟨W, cw, _, _⟩ : ∃ W : Set Site, W.Countable ∧ On W (perm g (perm g₁ B)) ∧ On Wᶜ (perm g Q) := by
    obtain ⟨_, ⟨W, _, c, f⟩, _⟩ := indep.perm g
    exact ⟨W, c, ⟨W, subset_rfl, c, f⟩, by placed⟩
  refine ⟨g * g₁, ?_⟩
  simp only [perm_mul]
  refine ⟨n, b, h.cancel θ1 s (ct.union cw) (by placed) (by placed) (by placed) (S.const.perm_mem g kq) (by placed) (by simpa) ?_⟩
  have key := dist_kernel_inf_sup (M := ⊤) (B := V) q a b (by simp) (by placed)
  rw [inf_top_eq, show exc ⊤ V = 1 - rk V by simp [exc]] at key
  rw [key, Emb.rk_eq]
  linarith [mul_le_mul_of_nonneg_right near (sub_nonneg.2 (rk_le_one V))]

end RankTwoForms.Descent.Image
