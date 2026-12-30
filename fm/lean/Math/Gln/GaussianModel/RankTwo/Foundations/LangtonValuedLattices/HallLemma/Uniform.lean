import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.IteratedImprovement
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Defs

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField.Hall

variable {E K : Lin} [Tensor E] [Complete E] [Tensor K] [ValuedField K] {ι κ ν β : Type} [Finite ι] [Finite κ] [Finite ν] [Finite β] {k : SubField E}
  {T T' Q R : Set Site} {r θ δ ε : ℝ}

namespace Hall

def pulled (B : K.Sub (κ ⊕ ν)) (g : Mat (κ ⊕ ν) κ) (X : K.Mod ι) (J : K.Mod (ι × κ)) (T : Set Site) (r θ ε : ℝ) : Pencil K ι κ :=
  ⟨X, twist θ X, (sub (B.right ι) ⊓ J.comap (g.right ι)).map (Mat.fst.right ι), θ, ε, hallLen' T ((sub B ⊓ (ball 0).comap .fst).map g) r X J⟩

theorem le_of_pulled {B : K.Sub (κ ⊕ ν)} {g : Mat (κ ⊕ ν) κ} {X : K.Mod ι} {J S} {G H : K.Sub κ} (inj : B ⊓ ker .fst = ⊥) (onto : B.map .fst = ⊤)
    (h : (pulled B g X J T' r θ ε).Valid T Q r → (pulled B g X J T' r θ ε).Bound G δ) (gΓ : (sub B ⊓ (ball 0).comap .fst).map g = S)
    (l : (B ⊓ G.comap .fst).map g ≤ H) (kills : twist θ (X ⊡ S) ≤ J) (pos : 0 ≤ θ) (lo : 0 ≤ r) (e : 0 ≤ ε) (d : 0 ≤ δ) (_ : T' ⊆ T) (_ : Disjoint T Q)
    (_ : On T B) (_ : On (T ∪ Q) G) (_ : On (T ∪ Q) H) (x : Lies (T ∪ Q)ᶜ X) (_ : Lies Qᶜ J) :
    hallLen' T' S r X J ≤ len (X ⊡ (S ⊓ sub H)) J + (δ * (Nat.card κ * (θ * rk (span X))) + ε) := by
  have oΓ : Lies T (sub B ⊓ (ball 0).comap .fst) := by sites
  have fΓ : (sub B ⊓ (ball 0).comap .fst).map .fst = ball 0 := by rw [Lin.Sub.map_inf_comap, ← Hom.map_map, onto]; simp
  have lΓ : sub B ⊓ (ball 0).comap .fst ≤ sub B := inf_le_left
  rw [pulled, gΓ] at h
  generalize sub B ⊓ (ball 0).comap .fst = Γ at *
  have oS : Lies T S := gΓ ▸ Class.map _ oΓ
  have w : X ⊡ S ≲ J := ⟨θ, kills⟩
  have row {Y : K.Mod ι} {Δ} (j : Δ ≤ Γ) : Y ⊡ Δ ≤ sub (B.right ι) :=
    span_le_iff.1 (span_product Y Δ ▸ inf_le_right.trans (right_mono (span_le_iff.2 (j.trans lΓ))))
  have key {Y Δ} (i : Y ≤ X) (j : Δ ≤ Γ) (p : Apart Y Δ) (q : Apart Y Γ) :
      len (Y ⊡ Δ.map .fst) ((sub (B.right ι) ⊓ J.comap (g.right ι)).map (Mat.fst.right ι)) = len (Y ⊡ Δ.map g) J := by
    have v : Y ⊡ Δ ≲ J.comap (g.right _) := (product_mono i j).trans_within (map_within_iff.1 (by rwa [← product_map _, gΓ]))
    have z : ker (Mat.fst.right ι) ⊓ sub (B.right ι) = ⊥ := by
      have := product_inf_ker (Y := (ball 0 : K.Mod ι)) (Z := sub B) .fst
      rw [show sub B ⊓ ker .fst = ⊥ by simpa using congr(sub $inj)] at this
      simpa [inf_comm] using this.symm
    rw [product_map _ p, product_map _ p, len_map_map _ _ _ (((row j).within.inf v).map _), len_map _ _ _ (map_within_iff.2 v),
      ← len_inf_of_le (row j), sup_inf_assoc_of_le _ inf_le_left, z, sup_bot_eq, inf_comm, len_inf_of_le (row j)]
  have z := twist_le X pos
  replace h := h ⟨z, le_rfl, by
      dsimp only
      rw [← product_ball, ← add_zero θ, ← twist_ball, product_twist, ← twist_product, ← fΓ, product_map _]
      exact Lin.Sub.map_mono _ (le_inf (row le_rfl) (map_le_iff.1 (by rwa [← product_map _, gΓ, twist_product]))),
    pos, e, fun Y i v y => by
      have := key i le_rfl (by sites) (by sites)
      rw [fΓ, gΓ, product_ball, twist_zero] at this
      exact this ▸ hallLen'_le S r _ i v (by sites), x, Lies.twist x _, by dsimp only; sites⟩
  dsimp only [Pencil.Bound] at h
  rw [← product_lat, lat, inf_comm, ← fΓ, ← Lin.Sub.map_inf_comap, key le_rfl inf_le_left (by sites) (by sites)] at h
  have m : (Γ ⊓ (sub G).comap .fst).map g ≤ S ⊓ sub H := le_inf (gΓ ▸ Lin.Sub.map_mono _ inf_le_left) (by grw [lΓ]; simpa using sub.mono l)
  grw [len_mono_left (product_mono_right (Y := X) m) J ((product_mono_right inf_le_left).trans_within w), len_le_mul_rk pos (le_refl (twist θ X))] at h
  linarith

variable (K) in
private structure Case (T : Set Site) {μ : Type} [Finite μ] (Ψ : E.Sub (μ ⊕ ι × κ)) extends Frame E K where
  θ : ℝ
  X : K.Mod ι
  Y : K.Mod μ
  apart : Disjoint W T
  off : On Wᶜ Ψ
  x : Lies U X ∧ X ≤ (sub C).pow _
  y : Lies U Y ∧ Y ≤ (sub C).pow _

def _root_.RankTwoForms.ValuedField.GeneralFor (T Q : Set Site) (S : K.Mod κ) (G : K.Sub κ) (ε : ℝ) {μ : Type} [Finite μ] (Ψ : K.Sub (μ ⊕ ι × κ)) : Prop :=
  ∀ (X : K.Mod ι) (Y J θ C), Lies (T ∪ Q)ᶜ X → Lies (T ∪ Q)ᶜ Y → (sub Ψ).relImage Y = J → 0 ≤ θ → twist θ (X ⊡ S) ≤ J → On (T ∪ Q)ᶜ C → Indep C Ψ →
    X ≤ (sub C).pow _ → Y ≤ (sub C).pow _ → hallLen' T S (rk G) X J ≤ len (X ⊡ (S ⊓ sub G)) J + ε * θ * rk C

theorem exists_general (rich : k.Rich) (all : ⊤ ≤ old k) {F : SubField E} (kF : k ≤ F) {B : E.Sub (κ ⊕ ν)} (g : Mat (κ ⊕ ν) κ) (mB : F B) (inj : B ⊓ ker .fst = ⊥)
    (onto : B.map .fst = ⊤) (oB : On (T ∪ T') B) (_ : Disjoint (T ∪ R) T') (cT : T.Countable) (cT' : T'.Countable) (cR : R.Countable) (lo : 0 ≤ r)
    (hi : r ≤ rk (B.map g)) (pos : 0 < ε) {ι μ : β → Type} [∀ b, Finite (ι b)] [∀ b, Finite (μ b)] (Ψ : ∀ b, E.Sub (μ b ⊕ ι b × κ)) :
    ∃ (G : E.Sub κ) (Q : Set Site), Q.Countable ∧ Disjoint (T ∪ R) Q ∧ F G ∧ On (T ∪ Q) G ∧ G ≤ B.map g ∧ rk G = r ∧
      ∀ (e : SitedFieldEmbedding E K) b, Neutral k e → GeneralFor T Q ((sub (e B) ⊓ (ball 0).comap .fst).map g) (e G) ε (e (Ψ b)) := by
  obtain ⟨V, cV, oΨ⟩ := exists_on_family Ψ
  replace cT := cT.union cT'; replace cR := cR.union cV
  obtain ⟨C, c⟩ := Finite.exists_le fun b => (Nat.card κ * Nat.card (ι b) : ℝ)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos pos) C
  have n : rk B = Nat.card κ := by simpa [inj, onto, rk_bot] using (rk_exact .fst B).symm
  obtain ⟨G, Q, cQ, dQ, kG, oG, rG, h⟩ := good rich all lo (hi.trans ((rk_map_le ..).trans n.le)) cT d
    (.range fun b => ⟨ι b, Case K (T ∪ T') (Ψ b), (·.toFrame), fun a => pulled (a.e B) g a.X ((sub (a.e (Ψ b))).relImage a.Y) T r a.θ (a.θ * (ε / 2 * rk a.C))⟩)
    (.inl ⟨Set.finite_range _, Set.forall_mem_range.2 fun b => ⟨.of_lies (·.x.1) (·.x.2),
      .of_lies (fun a => Lies.twist a.x.1 _) fun a => by simpa [pulled] using (twist a.θ).mono a.x.2,
      by simpa only [pulled, Lax.map_right] using ((Presented.of_sub (φ := Case.toFrame (K := K) (T := T ∪ T') (Ψ := Ψ b)) fun a => Class.right _ (On.compl oB a.apart)).inf
        (Presented.comap ⟨μ b, inferInstance, Ψ b, fun a => ⟨a.off, _, a.y, rfl⟩⟩ (g.right _))).map (Mat.fst.right _), _, half_pos pos, fun _ => le_rfl⟩⟩)
    _ (cT.union cR)
  have few : rk ((B ⊓ G.comap .fst).map g) ≤ r := by
    have a := rk_exact .fst (B ⊓ G.comap .fst)
    rw [inf_right_comm, inj, Lin.Sub.map_inf_comap, onto, bot_inf_eq, top_inf_eq, rk_bot] at a
    linarith [rk_map_le g (B ⊓ G.comap .fst)]
  obtain ⟨H, Q', cQ', dQ', mH, oH, l, l', rH⟩ := exists_larger (rich.hasPackingsAndSwaps_of_le_of_le kF (le_top.trans all)) (F.map (F.inf mB (F.comap (kF kG)))) (F.map mB)
    (Lin.Sub.map_mono g inf_le_left) few hi (cT.union cQ) (cT.union cR) (by sites) (by sites)
  refine ⟨H, T' ∪ (Q ∪ Q'), cT'.union (cQ.union cQ'), by sites, mH, by sites, l', rH, fun e b u => ?_⟩
  rintro X Y _ θ D x y rfl p kills oD ⟨W, oW, ψ⟩ lX lY
  replace h := h _ ⟨b, rfl⟩ ⟨⟨e, _, _, D, Set.inter_subset_left, On.inter oD oW⟩, θ, X, Y, by dsimp only; sites,
    On.mono (S := Wᶜ) (by simpa using ψ) (by simp), ⟨x, lX⟩, y, lY⟩ u (by dsimp only; sites) lX
  have ρ := rk_nonneg D
  have : On V (e (Ψ b)) := by simpa using oΨ b
  rw [Emb.rk_eq, rH]
  refine (le_of_pulled (Q := Q ∪ Q') (H := e H) (by simpa using congr(e $inj)) (by simpa using congr(e $onto)) (fun v => h (v.mono Set.subset_union_left)) rfl
    (by simpa using e.mono l) kills p lo (by positivity) d.le (by simp) (by sites) (by simpa) (by simp; sites) (by simp; sites) (by sites) (by sites)).trans ?_
  grw [rk_mono (span.mono lX), Lax.map_pow, span_sub, rk_pow]
  linear_combination θ * rk D * (small.le + δ * c b)

end Hall

theorem exists_hall_relative (rich : k.Rich) (all : ⊤ ≤ old k) {N : E.Sub κ} (n : k N) (oN : On T N) (cT : T.Countable) (cR : R.Countable) (lo : 0 ≤ r)
    (hi : r ≤ rk N) (pos : 0 < ε) {ι μ : β → Type} [∀ b, Finite (ι b)] [∀ b, Finite (μ b)] (Ψ : ∀ b, E.Sub (μ b ⊕ ι b × κ)) :
    ∃ (G : E.Sub κ) (Q : Set Site), Q.Countable ∧ Disjoint (T ∪ R) Q ∧ k G ∧ On (T ∪ Q) G ∧ G ≤ N ∧ rk G = r ∧
      ∀ (e : SitedFieldEmbedding E K) b, Neutral k e → GeneralFor T Q (lat (e N)) (e G) ε (e (Ψ b)) := by
  obtain ⟨C, c, i⟩ := rich.exists_isCompl (le_baseConstantPart n)
  obtain ⟨σ, T₁, fix, c₁, d₁, d₂, oC⟩ := exists_perm_fresh cT cR C
  replace i : IsCompl N (perm σ C) := On.fixed oN fix ▸ isCompl_hom i (perm σ).toHom
  apply k.perm_mem σ at c
  generalize perm σ C = C at *
  obtain ⟨B, mem, inj, onto, im⟩ : ∃ B : E.Sub (κ ⊕ κ), (∀ P : Class E, P N → P C → P B) ∧ B ⊓ ker .fst = ⊥ ∧ B.map .fst = ⊤ ∧ B.map .snd = N := by
    refine ⟨N.comap .snd ⊓ C.comap (.fst - .snd), fun P _ _ => by in_class, le_bot_iff.1 fun x m => ?_, top_le_iff.1 fun x _ => ?_,
      (map_le_iff.2 inf_le_left).antisymm fun x m => ⟨Sum.elim x x, by simpa, by simp⟩⟩
    · obtain ⟨⟨a, b⟩, z⟩ := m
      simp at a b z
      ext (j | j)
      exacts [congrFun z j, congrFun (mem_bot.1 (i.disjoint.le_bot ⟨a, by simpa [z] using b⟩)) j]
    · obtain ⟨y, a, z, b, rfl⟩ := mem_sup.1 (i.codisjoint.top_le (x := x) trivial)
      exact ⟨Sum.elim (y + z) y, by simpa [a, Pi.sub_def] using b, by simp [Pi.add_def]⟩
  obtain ⟨G, Q, cQ, dQ, kG, oG, l, rG, h⟩ := exists_general (K := K) rich all le_rfl .snd (mem _ n c) inj onto (mem _ (On.inl oN) oC) (by sites) cT c₁ cR lo (im.symm ▸ hi) pos Ψ
  rw [im] at l
  refine ⟨G, Q, cQ, dQ, kG, oG, l, rG, fun e b u => ?_⟩
  have v := u.unimodular (mem _ n c)
  have s : (sub (e B) ⊓ (ball 0).comap .fst).map .snd = lat (e N) := by
    rw [← lat_top, ← show (e B).map .fst = ⊤ by simpa using congr(e $onto), v, Lin.Sub.comap_map, inf_comm, sup_inf_assoc_of_le _ (lat_le_sub _), inf_comm,
      show sub (e B) ⊓ ker .fst = ⊥ by simpa using congr(sub (e $inj)), sup_bot_eq, ← v, ← Hom.map_map, im]
  exact s ▸ h e b u

theorem exists_hall_uniform' (rich : k.Rich) (all : ⊤ ≤ old k) {N : E.Sub κ} (n : k N) (oN : On T N) (cT : T.Countable) (cR : R.Countable) (lo : 0 ≤ r)
    (hi : r ≤ rk N) (pos : 0 < ε) {ι μ : β → Type} [∀ b, Finite (ι b)] [∀ b, Finite (μ b)] (Ψ : ∀ b, E.Sub (μ b ⊕ ι b × κ)) :
    ∃ (G : E.Sub κ) (Q : Set Site), Q.Countable ∧ Disjoint (T ∪ R) Q ∧ k G ∧ On (T ∪ Q) G ∧ G ≤ N ∧ rk G = r ∧
      ∀ (e : SitedFieldEmbedding E K) (b) (X : K.Mod (ι b)) (Y J θ), Neutral k e → Lies (T ∪ Q)ᶜ X → Lies (T ∪ Q)ᶜ Y → (sub (e (Ψ b))).relImage Y = J → 0 ≤ θ →
        twist θ (X ⊡ lat (e N)) ≤ J → hallLen' T (lat (e N)) r X J ≤ len (X ⊡ lat (e G)) J + ε * θ := by
  obtain ⟨G, Q, c, d, kG, o, l, rG, h⟩ := exists_hall_relative (K := K) rich all n oN cT cR lo hi pos Ψ
  exact ⟨G, Q, c, d, kG, o, l, rG, fun e b X Y J θ u x y j p kills => by
    simpa [rG, lat_inf_sub, inf_eq_right.2 (e.mono l)] using h e b u X Y J θ ⊤ x y j p kills (Class.top _) (by sites) (by simp) (by simp)⟩

theorem exists_hall_uniform (rich : k.Rich) (all : ⊤ ≤ old k) {N : E.Sub Unit} (n : k N) (oN : On T N) (cT : T.Countable) (cR : R.Countable) (lo : 0 ≤ r)
    (hi : r ≤ rk N) (pos : 0 < ε) {ι μ : β → Type} [∀ b, Finite (ι b)] [∀ b, Finite (μ b)] (Ψ : ∀ b, E.Sub (μ b ⊕ ι b)) :
    ∃ (G : E.Sub Unit) (Q : Set Site), Q.Countable ∧ Disjoint (T ∪ R) Q ∧ k G ∧ On (T ∪ Q) G ∧ G ≤ N ∧ rk G = r ∧
      ∀ (e : SitedFieldEmbedding E K) (b) (X : K.Mod (ι b)) (Y J θ), Neutral k e → Lies (T ∪ Q)ᶜ X → Lies (T ∪ Q)ᶜ Y → (sub (e (Ψ b))).relImage Y = J → 0 ≤ θ →
        twist θ (lat (e N) • X) ≤ J → hallLen T (lat (e N)) r X J ≤ len (lat (e G) • X) J + ε * θ := by
  obtain ⟨G, Q, c, d, kG, o, l, rG, h⟩ := exists_hall_uniform' (K := K) (ι := ι) (μ := μ) rich all n oN cT cR lo hi pos fun b => (Ψ b).comap (.prod 1 (.pull (·, ())))
  refine ⟨G, Q, c, d, kG, o, l, rG, fun e b X Y J θ u x y j p kills => ?_⟩
  have : On T (e N) := by simpa
  have : On (T ∪ Q) (e G) := by simpa
  rw [← len_product_unit ((smul_le_left (lat_mono (e.mono l))).trans_within ⟨θ, kills⟩)]
  exact h e b X Y _ θ u x y (by ext; simp [← j, Lin.Sub.Rel, Unique.forall_iff]) p (by simpa [product_eq_left] using left_mono (κ := Unit) kills)

end RankTwoForms.ValuedField
