import Gln.GaussianModel.SteinbergForms.Descent.Shadows.Hall.AlternatingPaths
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.CoinSubspaceClasses

namespace SteinbergForms.Descent.Shadow
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Set Maass Hall

variable {L Ω : Lin} [Tensor L] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {A T Q R V : Set Site} {Θ : L.Sub (Unit ⊕ Unit)} {g : L.Sub κ} {r ε δ : ℝ}

structure Generic (A T Q : Set Site) (Θ : L.Sub (Unit ⊕ Unit)) (g : L.Sub κ) (ε : ℝ) : Prop where
  on_sites : On (A ∪ Q) g
  hall {Ω : Lin} [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding L Ω) {ι : Type} [Finite ι] {X : Ω.Sub ι} {Y : Ω.Sub (ι × κ)} :
    On (A ∪ T ∪ Q)ᶜ X → On (A ∪ Q)ᶜ Y → ∃ X' ≤ X, On Aᶜ X' ∧
      rk g * (rk X - rk X') + exc (X'.left κ) (turn (j Θ) Y) ≤ exc (X.tens (j g)) (turn (j Θ) Y) + ε * rk X

theorem Generic.mono (h : Generic A T Q Θ g ε) (l : ε ≤ δ) : Generic A T Q Θ g δ :=
  ⟨h.on_sites, fun j _ _ _ _ x y => let ⟨X, a, b, c⟩ := h.hall j x y; ⟨X, a, b, c.trans (by gcongr; simp)⟩⟩

theorem Generic.map (h : Generic A T Q Θ g ε) (e : SitedFieldEmbedding L Ω) : Generic A T Q (e Θ) (e g) ε :=
  ⟨e.on h.on_sites, fun j _ _ _ _ x y => by simpa using h.hall (j.comp e) x y⟩

theorem Generic.copy (h : Generic A T Q Θ g ε) (σ : Equiv.Perm Site) : Generic (σ '' A) (σ '' T) (σ '' Q) (perm σ Θ) (perm σ g) ε := by
  refine ⟨image_union .. ▸ On.image h.on_sites σ, fun j _ _ X Y x y => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X', perm σ X' = X := ⟨_, perm_perm_inv σ X⟩
  obtain ⟨Y, rfl⟩ : ∃ Y', perm σ Y' = Y := ⟨_, perm_perm_inv σ Y⟩
  simp only [← image_union, ← σ.image_compl, on_image_perm] at x y
  obtain ⟨X', a, b, c⟩ := h.hall j x y
  refine ⟨perm σ X', (perm σ).mono a, σ.image_compl A ▸ On.image b σ, ?_⟩
  simpa only [j.map_perm, ← map_turn, ← perm_tens, ← Lax.map_left, Emb.excess_hom_eq, Emb.rk_eq] using c

omit [Tensor L] in
theorem mem_after {Φ : L.Sub (κ ⊕ Unit)} {x z} : Sum.elim x z ∈ after Φ Θ ↔ ∃ y, Sum.elim x y ∈ Φ ∧ Sum.elim y z ∈ Θ := by
  simp only [after, mem_unpack, mem_top, true_and, mem_inf, mem_comap, Mat.pull_app]
  congr! 4 <;> ext (_ | _) <;> rfl

theorem isPacking_after {Φ : L.Sub (κ ⊕ Unit)} (p : IsPacking Φ) (q : IsPacking Θ) : IsPacking (after Φ Θ) := by
  have h : Packs (after Φ Θ) (packBase Φ) := by
    constructor <;> simp only [mem_after]
    · exact fun x => .trans ⟨fun ⟨_, y, a, _⟩ => ⟨y, a⟩, fun ⟨y, a⟩ => ((q.auto.source y).2 (by simp)).imp fun _ b => ⟨y, a, b⟩⟩ (p.packs.source x)
    · exact fun z => let ⟨y, b⟩ := q.packs.target z; (p.packs.target y).imp fun _ a => ⟨y, a, b⟩
    · exact fun ⟨_, a, b⟩ => (p.packs.zero_iff a).trans (q.packs.zero_iff b)
  refine ⟨⟨_, h.map_fst⟩, h.map_snd, ?_, ?_⟩ <;> refine le_bot_iff.1 fun x ⟨m, z⟩ => ?_ <;>
    have := h.zero_iff ((Sum.elim_comp_inl_inr x).symm ▸ m) <;> simp_all [funext_iff]

omit [Tensor L] in
theorem pack_after (Φ : L.Sub (κ ⊕ Unit)) (Y : L.Sub (ι × κ)) : pack (packAlong ι (after Φ Θ)) Y = turn Θ (pack (packAlong ι Φ) Y) := by
  ext z; simp only [mem_turn, mem_pack, mem_packAlong, mem_after]
  exact ⟨fun ⟨x, m, h⟩ => by choose y a b using h; exact ⟨(y · ()), ⟨x, m, a⟩, b⟩, fun ⟨y, ⟨x, m, a⟩, b⟩ => ⟨x, m, fun i => ⟨_, a i, b i⟩⟩⟩

theorem exists_generic [Complete L] [IsRich L] (κ : Type) [Finite κ] [Nonempty κ] (a : (A ∪ T).Countable) (d : Disjoint A T) (q : IsPacking Θ)
    (oΘ : On (A ∪ T) Θ) (cR : R.Countable) (lo : 0 < r) (hi : r ≤ 1) (e : 0 < ε) :
    ∃ (Q : Set Site) (g : L.Sub κ), Q.Countable ∧ Disjoint Q R ∧ rk g = r ∧ Generic A T Q Θ g ε := by
  have pos : (0 : ℝ) < Nat.card κ := Nat.cast_pos.2 Nat.card_pos
  replace hi : r ≤ Nat.card κ := hi.trans (Nat.one_le_cast.2 Nat.card_pos)
  obtain ⟨Φ, p, -, off⟩ := (rich_top (Ω := L)).ample.exists_packing κ (cR.union a)
  obtain ⟨S, l, s, oΦ⟩ := On.exists_countable off
  obtain ⟨V, G₀, ⟨c, sub, fresh⟩, o₀, r₀, bound⟩ := fine (t := r / Nat.card κ) (isPacking_after p q) ((a.mono subset_union_left).union s)
    (by positivity) ((div_le_one pos).2 hi) (div_pos e pos) _ (cR.union a)
  obtain ⟨G, eG⟩ : ∃ G, G = pack (packAlong κ Φ) ((unpack Φ G₀).left κ) := ⟨_, rfl⟩
  have oG : On V G := have : On V Φ := On.mono oΦ (by venn sub); eG ▸ Class.pack _ (Class.packAlong _ this) (Class.left _ (Class.unpack _ this o₀))
  have rG : rk G = r := by
    rw [eG, ← (p.along κ).rk_unpack, (p.along κ).unpack_pack, inf_eq_left.2, rk_left, p.packs.rk_unpack, r₀, mul_div_cancel₀ _ pos.ne']
    exact fun x m => mem_pow.2 fun i => mem_pow.1 (p.packs.unpack_le G₀ (mem_left.1 m i.2)) i.1
  refine ⟨V \ A, G, c.mono sdiff_subset, by venn fresh l, rG, On.mono oG (by venn), fun {Ω _ _} j ι _ X Y x y => ?_⟩
  replace bound := @bound Ω _ _ j ι _ X
  replace eG := congrArg (j ·) eG
  rw [show j (after Φ Θ) = after (j Φ) (j Θ) by simp [after]] at bound
  simp only [Hom.map_pack, Hom.map_packAlong, Lax.map_left, Hom.map_unpack] at eG
  replace p := p.hom j.toHom; replace q := q.hom j.toHom; apply j.on at oΦ; apply j.on at oΘ; apply j.on at oG
  rw [rG]; rw [← j.rk_eq] at rG
  generalize j Φ = Φ, j Θ = Θ, j G = G, j G₀ = G₀ at *
  obtain ⟨φ, same⟩ := exists_emb q
  have still {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : On (A ∪ T)ᶜ X) : φ X = X := same X ▸ q.pack_left (On.indep_compl oΘ x).symm
  have oJ : On (A ∪ Vᶜ) (turn Θ Y) := Class.turn_mem _ (On.mono oΘ (by venn fresh l)) (On.mono y (by venn))
  have eK : pack (packAlong ι (after Φ Θ)) (X.left κ ⊓ Y) = pack (packAlong ι Φ) (X.left κ ⊓ turn Θ Y) := by
    simp [pack_after, same, still (On.mono x (by venn)), still (On.mono oΦ (by venn l))]
  generalize turn Θ Y = J at *
  have iX : Indep X Φ := On.indep x oΦ (by venn sub)
  have iΘ : Indep X Θ := On.indep x oΘ (by venn)
  have iJ : Indep J Φ := On.indep oJ oΦ (by venn sub l)
  replace x : On Vᶜ X := On.mono x (by venn)
  have b := bound (K := pack (packAlong ι Φ) (X.left κ ⊓ J)) ⟨x, by unfold after unpack; indep, (pack_mono inf_le_left).trans (p.pack_left iX).le,
    Class.pack _ (Class.packAlong _ (On.inl (On.inr oΦ))) (Class.inf _ (Class.left _ (On.inr x)) (On.mono oJ (by venn))), _,
    Class.inf _ (Class.left _ x) (On.mono y (by venn)), eK⟩
  rw [surplus] at b
  have oZ := crowd_off (S := A ∪ S) (c := 1 - r / Nat.card κ) (K := pack (packAlong ι Φ) (X.left κ ⊓ J))
  generalize crowd (A ∪ S) _ (pack (packAlong ι Φ) (X.left κ ⊓ J)) = Z at b oZ
  refine ⟨X ⊓ Z, inf_le_left, Class.inf _ (On.mono x (by venn sub)) (On.mono oZ (by venn)), ?_⟩
  have iZ := (On.indep_compl (On.inr oΦ) oZ).symm
  have iG := (On.indep_compl oG x).symm
  subst eG
  have e₁ : rk (pack (packAlong ι Φ) (X.left κ ⊓ J) ⊓ Z) = rk ((X ⊓ Z).left κ ⊓ J) / Nat.card κ := by
    rw [← p.rk_packAlong (by indep), show (X ⊓ Z).left κ ⊓ J = X.left κ ⊓ J ⊓ Z.left κ by ext; simp [forall_and, and_right_comm],
      (p.along ι).pack_inf _ (Z.left κ), p.pack_left iZ]
  have e₂ : rk ((X.left κ ⊓ J) ⊓ (unpack Φ G₀).right ι) ≤ rk (pack (packAlong ι Φ) (X.left κ ⊓ J) ⊓ G₀.pow ι) := by
    rw [← (p.along ι).rk_unpack]; refine rk_mono fun v m => ?_
    choose y a b using fun i => mem_unpack.1 (mem_right.1 m.2 i)
    have n : Sum.elim v (fun i => y i ()) ∈ packAlong ι Φ := mem_packAlong.2 b
    exact mem_unpack.2 ⟨_, ⟨mem_pack.2 ⟨v, m.1, n⟩, mem_pow.2 a⟩, n⟩
  have e₃ : rk (X.tens (pack (packAlong κ Φ) ((unpack Φ G₀).left κ)) ⊓ J) ≤ Nat.card κ * rk ((X.left κ ⊓ J) ⊓ (unpack Φ G₀).right ι) := by
    rw [← rk_left, ← (p.along _).rk_unpack]; refine rk_mono fun v m => ?_
    obtain ⟨y, a, n⟩ := mem_unpack.1 m
    have u := ((p.along _).mem_pack_iff n).1 ((p.pack_left (Y := X.left κ ⊓ J) (by indep)).ge ⟨a.1.1, a.2⟩)
    exact mem_left.2 fun j => ⟨mem_left.1 u j, mem_right.2 fun i => mem_left.1 (((p.along κ).mem_pack_iff (x := fun q => v ((i, q.1), q.2))
      (mem_packAlong.2 fun q => mem_packAlong.1 n (i, q))).1 (mem_right.1 a.1.2 i)) j⟩
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, rk_left, rk_tens iG, rG]
  rw [e₁] at b; replace b := e₂.trans b; field_simp at b
  linarith [mul_le_mul_of_nonneg_left (rk_mono (inf_le_right : X ⊓ Z ≤ Z)) (sub_nonneg.2 hi)]

theorem Generic.subquot [Complete L] [IsRich L] (h : Generic A T Q Θ g ε) (c : (A ∪ T ∪ Q).Countable) (v : V.Countable) (d : Disjoint Q (A ∪ T))
    (p : IsPacking Θ) (oΘ : On (A ∪ T) Θ) {B Z : L.Sub ι} {J : L.Sub (ι × κ)} (l : B ≤ Z) (k : B.left κ ≤ J) (b : On (A ∪ T ∪ Q)ᶜ B)
    (z : On (A ∪ T ∪ Q)ᶜ Z) (t : turned p A J) (o : On Qᶜ J) (off : On Vᶜ B ∧ On Vᶜ Z ∧ On Vᶜ J) :
    ∃ U, B ≤ U ∧ U ≤ Z ∧ On Aᶜ U ∧ On Vᶜ U ∧ rk g * (rk Z - rk U) + exc (U.left κ) J ≤ exc (Z.tens g) J + ε * (rk Z - rk B) := by
  have a : A.Countable := c.mono (by venn)
  have q := c.mono subset_union_right
  have := moves_neBot q
  have := moves_neBot v
  obtain ⟨Y, y, rfl⟩ : ∃ Y, On (A ∪ Q)ᶜ Y ∧ turn Θ Y = J := by
    obtain ⟨Y, y, e⟩ := t
    obtain ⟨σ, f, f', m, m'⟩ := ((moves_fix (On.compl oΘ d)).and ((moves_fix o).and ((moves_off q Y).and (Movable.off (Ω := L) a)))).exists
    exact ⟨perm σ Y, compl_union .. ▸ On.inter (m' y m) m, by rw [← f', ← e, map_turn, f]⟩
  obtain ⟨C, -, oC, i⟩ := rich_top.exists_isCompl_off auxiliaryOperator_top c b
  have r {X} (x : X ≤ C) : rk (B ⊔ X) = rk B + rk X := by simpa [(i.disjoint.mono_right x).eq_bot, rk_bot] using rk_sup_add_inf B X
  have e := r (inf_le_left (b := Z))
  rw [← sup_inf_assoc_of_le _ l, i.sup_eq_top, top_inf_eq] at e
  obtain ⟨X, x, oX, hall⟩ := h.hall (.id L) (Class.inf _ oC z) y
  simp only [SitedFieldEmbedding.id_apply] at hall
  generalize turn Θ Y = J at *
  obtain ⟨σ, f₁, f₂, f₃, m, m'⟩ := ((moves_fix off.1).and ((moves_fix off.2.1).and ((moves_fix off.2.2).and
    ((moves_off v (B ⊔ X)).and (Movable.off (Ω := L) a))))).exists
  refine ⟨perm σ (B ⊔ X), f₁.ge.trans ((perm σ).mono le_sup_left), ((perm σ).mono (sup_le l (x.trans inf_le_right))).trans f₂.le,
    m' (Class.sup _ (On.mono b (by venn)) oX) m, m, ?_⟩
  have u : exc ((perm σ (B ⊔ X)).left κ) J ≤ exc (X.left κ) J := by
    conv_lhs => rw [← f₃, ← Lax.map_left, Emb.excess_hom_eq, left_sup]
    grw [excess_sup_le₂, excess_eq_zero₂.2 k, zero_add]
  have w : exc ((C ⊓ Z).tens g) J ≤ exc (Z.tens g) J := excess_mono₃ (fun _ m => mem_tens.2 ⟨fun a => ((mem_tens.1 m).1 a).2, (mem_tens.1 m).2⟩) le_rfl
  rw [Emb.rk_eq, r (x.trans inf_le_left), e]; linarith

end SteinbergForms.Descent.Shadow
