import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.Packings
import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.Stone

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Spectrum
open Set Filter Topology Galois Equiv GaussianFoundations.Flag

variable {K L N : Lin} [Sited K] [Sited L] [Sited N] {a b X Y Z : L.Sub Unit} {ε : ℝ}

theorem onPiece_of_indep (i : Indep (a.prod b) (X.prod Y)) : onPiece a b X Y = exc (a ⊓ Y ⊔ b ⊓ Y) X := by
  obtain ⟨g, e, k, p, q⟩ := ((onPiece_eq a b X Y).and (eventually_conj i)).exists
  have inj {a b c d : L.Sub Unit} (h : a.prod b = c.prod d) : a = c ∧ b = d :=
    ⟨by simpa using congrArg (·.map .fst) h, by simpa using congrArg (·.map .snd) h⟩
  simp only [Lax.map_prod] at p q
  rw [e, ← (perm k).excess_hom_eq (a ⊓ Y ⊔ _)]; simp [inj p, inj q]

def specFlag (a b : L.Sub Unit) : Flag (L.Sub Unit) := Classical.epsilon fun y => ∀ X, y.meanOn X = meanRk a b X

structure Close (a b : L.Sub Unit) (θ ε : ℝ) (X Y : L.Sub Unit) : Prop where
  low {A B} : X ≤ A → A ≤ B → B ≤ Y → (θ - ε) * (rk B - rk A) ≤ onPiece a b A B
  high : onPiece a b X Y ≤ (θ + ε) * (rk Y - rk X)

theorem exists_subquot (S : Subquot L Unit) (hb : On ∅ S.bot) (ht : On ∅ S.top) (h : S.bot = ⊥ ∨ S.top = ⊤) (x : S.bot ≤ X) (l : X < Y) (y : Y ≤ S.top) :
    ∃ (N : Lin) (_ : Sited N) (φ : Lax L N), Good φ ∧ φ S.bot = ⊥ ∧ φ S.top = ⊤ ∧ φ X < φ Y ∧
      ∀ {a b θ ε}, Close a b θ ε X Y → Close (φ a) (φ b) θ ε (φ X) (φ Y) := by
  let _ := subquotSited S hb ht
  have g := good_subquot S hb ht h
  have r {X} (x : S.bot ≤ X) (y : X ≤ S.top) : S.raise (S.lax X) = X := by simp [S.raise_lax, x, y]
  have rx := r x (l.le.trans y); have ry := r (x.trans l.le) y
  have e (a b A B) : onPiece a b (S.raise A) (S.raise B) = S.size * onPiece (S.lax a) (S.lax b) A B := by
    obtain ⟨k, p, q⟩ := ((onPiece_eq a b (S.raise A) (S.raise B)).and (onPiece_eq (S.lax a) (S.lax b) A B)).exists
    have i (c : L.Sub Unit) : S.raise (S.lax c ⊓ B) = S.bot.pow Unit ⊔ c ⊓ S.raise B := by
      rw [S.raise_inf, S.raise_lax, sup_comm, sup_inf_assoc_of_le _ (S.le_raise B), inf_assoc, inf_eq_right.2 (S.raise_le B)]
    rw [p, q, ← g.map_perm, ← g.map_perm]; refine .trans ?_ (S.excess_raise ..)
    rw [S.raise_sup, i, i, exc, exc, ← sup_sup_distrib_left, sup_comm (S.bot.pow _), sup_assoc _ (S.bot.pow _), sup_eq_right.2 (S.le_raise A)]
  have w (A B : S.lin.Sub Unit) : rk (S.raise B) - rk (S.raise A) = S.size * (rk B - rk A) := by rw [S.rk_raise, S.rk_raise]; ring
  refine ⟨_, _, _, g, S.raise_inj.1 (by simp [r le_rfl S.lt.le]), S.raise_inj.1 (by simp [r S.lt.le le_rfl]),
    (S.lax.mono l.le).lt_of_ne fun e => l.ne (by rw [← rx, e, ry]), fun {a b θ ε} c => ⟨fun {A B} p k q => ?_, ?_⟩⟩ <;>
    refine le_of_mul_le_mul_left ?_ S.size_pos <;> rw [← e, mul_left_comm, ← w]
  exacts [c.low (rx.ge.trans (S.raise_le_iff.2 p)) (S.raise_le_iff.2 k) ((S.raise_le_iff.2 q).trans ry.le), by rw [rx, ry]; exact c.high]

theorem exists_good_limit {I : Type} (𝒰 : Ultrafilter I) {N : I → Lin} [∀ i, Sited (N i)] {φ : ∀ i, Lax L (N i)} (h : ∀ i, Good (φ i)) :
    ∃ (M : Lin) (_ : Sited M) (Λ : SitedUltraproduct 𝒰 N M) (_ : Λ.Termwise) (ψ : Lax L M), Good ψ ∧ ∀ X : L.Sub Unit, ψ X = Λ.lim fun i => φ i X := by
  let P := Families.supported N
  obtain ⟨M, _, Λ, _⟩ := UltraOn.exists_sited 𝒰 P
  have p {ι : Type} [Finite ι] (X : L.Sub ι) : P fun i => φ i X := (exists_on X).imp fun _ o => ⟨o.1, fun i => (h i).on o.2⟩
  refine ⟨M, ‹_›, Λ, ‹_›, ⟨fun X => Λ.lim fun i => φ i X, by simp, by simp,
    fun {_ _ _ _ f X Y} l => (Λ.lim_mono (p X) (P.comap (p Y)) (.of_forall fun i => (φ i).le_comap l)).trans (Λ.lim_comap f (p Y)).le⟩,
    ⟨by simp [(h _).map_perm, p], ?_, fun a => tendsto_nhds_unique (Λ.tendsto_rk (p _)) (by simp [(h _).rk_eq a]),
      fun a b s i => by simp [(h _).map_sup a b s i, p]⟩, fun _ => rfl⟩
  rintro ι _ A a κ _ Y ⟨S, x, y⟩
  obtain ⟨Y, q, rfl⟩ := Λ.surjective Y
  obtain ⟨g, k, T, e, e', o⟩ := Λ.exists_apart (p A) q x y
  replace p := P.perm_mem g (p A); replace q := P.perm_mem k q
  dsimp only; rw [← e, ← e', ← Λ.lim_tens p q]
  exact tendsto_nhds_unique ((Λ.tendsto_rk (P.tens p q)).congr fun i => ((h i).free a).perm g ⟨T, o i⟩) ((Λ.tendsto_rk p).mul (Λ.tendsto_rk q))

theorem Close.loose {θ} (h : Close a b θ 0 ⊥ ⊤) (ha : Loose a) (hb : Loose b) : rk (a ⊔ b) = θ ∧ Loose (a ⊔ b) ∧ Loose (a ⊓ b) := by
  have e (X) : onPiece a b ⊥ X = θ * rk X ∧ onPiece a b X ⊤ = θ * (1 - rk X) := by
    have p := h.low le_rfl (bot_le (a := X)) le_top; have q := h.low (bot_le (a := X)) le_top le_rfl; have r := h.high
    simp [rk_bot] at p q r; constructor <;> linarith [(cuts ha hb).add (bot_le (a := X)) le_top]
  have r : rk (a ⊔ b) = θ := by simpa using (onPiece_of_indep ((Apart _).prod (Class.bot _) (Class.top _)).symm).symm.trans (e ⊤).1
  refine ⟨r, loose_of_far fun X => (rk_inf_join a b ⊤ (bot_le (a := X))).mono fun g h => ?_,
    loose_of_far fun X => (rk_inf_meet ha hb (bot_le (a := X)) le_top).mono fun g h => ?_⟩ <;> simp [(e _).2, (e X).1, rk_bot] at h ⊢
  exacts [by linear_combination h - rk X * r, by linear_combination h + rk X * (r - rk_sup_add_inf a b)]

variable [Complete L]

def theta (a b : L.Sub Unit) : Stone L → ℝ := Classical.epsilon (IsLevelFunctionOf · (specFlag a b))

section
variable (ha : Free a) (hb : Free b)
include ha hb

theorem meanOn_specFlag : ∀ X, (specFlag a b).meanOn X = meanRk a b X :=
  Classical.epsilon_spec (p := fun y : Flag _ => ∀ X, y.meanOn X = meanRk a b X) <|
    let ⟨y, h, _⟩ := exists_flags (loose ha) (loose hb) (.id L) (loose ha) (loose hb) (.inl rfl); ⟨y, by simpa using h⟩

theorem meanOn_map_specFlag (σ : SitedFieldEmbedding L N) (ha' : Free (σ a)) (hb' : Free (σ b)) (X) :
    ((specFlag a b).map (.ofEmb σ.toEmb)).meanOn X = meanRk (σ a) (σ b) X := by
  obtain ⟨y, h, k⟩ := exists_flags (loose ha) (loose hb) σ (loose ha') (loose hb') (.inl rfl)
  rw [← k, one_mul, eq_of_meanOn (y := specFlag a b) (z := y) (by simp [meanOn_specFlag ha hb, ← h])]

theorem isLevelFunctionOf_theta_specFlag : IsLevelFunctionOf (theta a b) (specFlag a b) := by
  have e := meanOn_specFlag ha hb
  replace ha := loose ha; replace hb := loose hb
  refine Classical.epsilon_spec (p := (IsLevelFunctionOf · (specFlag a b))) ?_
  generalize specFlag a b = y at *
  obtain ⟨z, f, -⟩ := exists_flags ha hb (.id L) ha hb (.inr rfl)
  replace f (X) : z.meanOn X = -meanRk a b X := by simp [← f]
  have opp : y + z = 0 := add_eq_zero_of_meanOn (by simp [e, f])
  have o {y : Flag (L.Sub Unit)} (h : ∀ k X, y.meanOn (perm k X) = y.meanOn X) (t) : On ∅ (y t) := ⟨∅, le_rfl, countable_empty, fun k _ =>
    DFunLike.congr_fun (eq_of_meanOn (y := y.map (.ofEmb (perm k))) fun X => by simpa [h] using (Map.isEmb_ofEmb (perm k)).meanOn y (perm k⁻¹ X)) t⟩
  have sl {s t} (k : s ≤ t) := meanOn_slice y (bot_le (a := ⊤)) k
  simp only [top_inf_eq, bot_inf_eq, e] at sl
  refine exists_isLevelFunctionOf (a := -1) (b := 2) (fun t => ⟨z.above (-t), o (by simp [e, meanRk_perm ha hb]) t,
    In.above (P := (On ∅ ·)) (o (by simp [f, meanRk_perm ha hb])) (On.closed _ _) _, fun X => ?_⟩) ?_ ?_
  · rw [← rk_sup_add_inf, ← split_of_meanOn opp (by simp [e, f]), ← inf_inf_distrib_left, (isCompl_above opp t).inf_eq_bot]; simp
  · refine tendsto_const_nhds_iff.1 (y.tendsto_atBot.congr' ((eventually_le_atBot _).mono fun t k => (eq_of_le_of_rk_le (y.step_le k) ?_).symm))
    linarith [(sl k).2, (isMean ha hb).mono (cuts ha hb) (y.step_le k)]
  · refine tendsto_const_nhds_iff.1 (y.tendsto_atTop.congr' ((eventually_ge_atTop _).mono fun t k => eq_of_le_of_rk_le (y.step_le k) ?_))
    linarith [(sl k).1, (isMean ha hb).le (y.step_le k), (cuts ha hb).le (y.step_le k)]

theorem image_theta [Complete N] (σ : SitedFieldEmbedding L N) (ha' : Free (σ a)) (hb' : Free (σ b)) :
    ((stone L).map (theta a b) (isLevelFunctionOf_theta_specFlag ha hb).1).image σ.toEmb = (stone N).map (theta (σ a) (σ b)) (isLevelFunctionOf_theta_specFlag ha' hb').1 :=
  (isLevelFunctionOf_theta_specFlag ha hb).image _ (eq_of_meanOn (fun X => (meanOn_specFlag ha' hb' X).trans (meanOn_map_specFlag ha hb σ ha' hb' X).symm) ▸ isLevelFunctionOf_theta_specFlag ha' hb')

theorem rk_inf_le {t} (o : On ∅ Z) (l : Z ≤ specFlag a b t) : rk (a ⊓ b ⊓ Z) ≤ (rk a + rk b - t) * rk Z := by
  have i {ι κ : Type} [Finite ι] [Finite κ] (A : L.Sub ι) {Z : L.Sub κ} (o : On ∅ Z) : Indep A Z := On.indep (on_univ A) o (by simp)
  have m := isMean (loose ha) (loose hb)
  have p := m.le (bot_le (a := Z))
  rw [m.bot, onPiece_of_indep (i _ (by in_class)), excess_bot₂, ← meanOn_specFlag ha hb] at p
  have q := ((const t).integrates_meanOn Z).le ((specFlag a b).integrates_meanOn Z) fun s => sub_le_sub_right (rk_mono (by
    rw [const_apply]; split_ifs with k; exacts [by simpa using l.trans (step_le _ k), by simp])) _
  rw [meanOn_const] at q; rw [inf_inf_distrib_right]
  linarith [rk_sup_add_inf (a ⊓ Z) (b ⊓ Z), loose ha (i a o), loose hb (i b o)]

end

variable (L) in
structure Pair where
  (a b : L.Sub Unit)
  ha : Free a
  hb : Free b

theorem exists_close (x : Stone L) (s : Finset (Pair L)) (e0 : 0 < ε) :
    ∃ (N : Lin) (_ : Sited N) (φ : Lax L N), Good φ ∧ ∀ p ∈ s, Close (φ p.a) (φ p.b) (theta p.a p.b x) ε ⊥ ⊤ := by
  have c (p : Pair L) := cuts (loose p.ha) (loose p.hb); have m (p : Pair L) := isMean (loose p.ha) (loose p.hb)
  obtain ⟨Z, n, o, z⟩ : ∃ Z : L.Sub Unit, Z ≠ ⊥ ∧ On ∅ Z ∧ ∀ p ∈ s, Z ≤ specFlag p.a p.b (theta p.a p.b x - ε) ∧
      Disjoint Z (specFlag p.a p.b (theta p.a p.b x + ε / 2)) := by
    choose Z h l d using fun p : Pair L => (isLevelFunctionOf_theta_specFlag p.ha p.hb).near x (sub_lt_self _ e0) (lt_add_of_pos_right _ (half_pos e0))
    have : x ∈ basic (s.inf Z) := s.inf_induction (p := (x ∈ basic ·)) (by simp) (fun _ a _ b => basic_inf.ge ⟨a, b⟩) fun p _ => h p
    exact ⟨(s.inf Z).1, fun e => by simp [show s.inf Z = ⊥ from Subtype.ext e] at this, (s.inf Z).2.choose_spec.1,
      fun p k => ⟨le_trans (s.inf_le (f := Z) k) (l p), (d p).mono_left (s.inf_le (f := Z) k)⟩⟩
  obtain ⟨X, Y, lt, y, gap⟩ : ∃ X Y, X < Y ∧ Y ≤ Z ∧ ∑ p ∈ s, (onPiece p.a p.b X Y - (meanRk p.a p.b Y - meanRk p.a p.b X)) < ε / 2 * (rk Y - rk X) := by
    by_contra! h
    have := IsMean.sum (e := fun X Y => ε / 2 * (rk (Y ⊓ Z) - rk (X ⊓ Z))) c m s (fun _ _ _ _ _ => by linarith) (fun X Y l => ?_) (bot_le (a := ⊤))
    · simp only [top_inf_eq, bot_inf_eq, rk_bot] at this; exact n (rk_eq_zero.1 ((rk_nonneg _).antisymm' (by nlinarith)))
    obtain e | k := (inf_le_inf_right Z l).eq_or_lt
    · rw [e, sub_self, mul_zero]; exact s.sum_nonneg fun p _ => sub_nonneg.2 ((m p).le l)
    exact (h _ _ k inf_le_right).trans (s.sum_le_sum fun p _ => by
      linarith [(c p).split Z l, (m p).le (sup_le_sup_right l Z), (m p).modular X Z, (m p).modular Y Z])
  obtain ⟨R, r, ox, oy⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  obtain ⟨N, _, i, b, h⟩ := exists_hides L r
  replace ox : On ∅ (b X) := h.on (On.inl ox); replace oy : On ∅ (b Y) := h.on (On.inl oy)
  have g := h.good r
  have l : b X < b Y := (b.mono lt.le).lt_of_ne (mt b.eq_iff.1 lt.ne)
  obtain ⟨N₁, _, φ, g₁, -, t₁, l₁, c₁⟩ := exists_subquot ⟨⊥, b Y, l.bot_lt⟩ (Class.bot _) oy (.inl rfl) bot_le l le_rfl
  dsimp only at t₁; rw [t₁] at l₁ c₁
  obtain ⟨N₂, _, ψ, g₂, b₂, t₂, -, c₂⟩ := exists_subquot ⟨_, ⊤, l₁⟩ (g₁.on ox) (Class.top _) (.inr rfl) le_rfl l₁ le_rfl
  dsimp only at b₂ t₂ c₂; rw [b₂, t₂] at c₂
  have sl {N : Lin} [Sited N] {y : Flag (N.Sub Unit)} {A B Z θ} (k : A ≤ B) (l : B ≤ Z) (z : Z ≤ y (θ - ε) ∧ Disjoint Z (y (θ + ε / 2))) :
      y.meanOn B - y.meanOn A ∈ Icc ((rk B - rk A) * (θ - ε)) ((rk B - rk A) * (θ + ε / 2)) := by
    simpa only [inf_eq_left.2 (l.trans z.1), inf_eq_left.2 (k.trans (l.trans z.1)), (z.2.mono_left l).eq_bot, (z.2.mono_left (k.trans l)).eq_bot,
      sub_self, sub_zero] using meanOn_slice y k (by linarith : θ - ε ≤ θ + ε / 2)
  refine ⟨N₂, _, _, g₂.comp (g₁.comp g), fun p k => c₂ (c₁ ⟨fun {A B} _ l u => ?_, ?_⟩)⟩
  · have := (sl (y := (specFlag p.a p.b).map (.ofEmb i.toEmb)) (Z := i Z) l (u.trans ((b.mono y).trans (h.off (On.mono o (empty_subset _))).le))
      ⟨i.mono (z p k).1, disjoint_iff.2 (by simpa using congrArg (i ·) (z p k).2.eq_bot)⟩).1
    simp only [meanOn_map_specFlag p.ha p.hb i (g.free p.ha) (g.free p.hb)] at this
    linarith [(isMean (loose (g.free p.ha)) (loose (g.free p.hb))).le l]
  have e : onPiece (i p.a) (i p.b) (b X) (b Y) = onPiece p.a p.b X Y := by
    obtain ⟨S, c, l, oa, ob⟩ := Site.exists_large ((Site.eventually_subset r).and ((eventually_on p.a).and (eventually_on p.b)))
    obtain ⟨g, d, e, f⟩ := ((eventually_disjoint c).and ((onPiece_eq p.a p.b X Y).and (onPiece_eq (i p.a) (i p.b) (b X) (b Y)))).exists
    rw [e, f, ← b.excess_hom_eq]; simp [h.off (On.compl (On.image oa g) (d.mono_left l)), h.off (On.compl (On.image ob g) (d.mono_left l))]
  rw [e, b.rk_eq, b.rk_eq]
  have := (sl lt.le y (z p k)).2
  simp only [meanOn_specFlag p.ha p.hb] at this
  linarith [s.single_le_sum (fun p _ => sub_nonneg.2 ((m p).le lt.le)) k]

theorem exists_point {i : SitedFieldEmbedding K L} (h : Scalars i) (x : Stone L) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (φ : Lax L Ω), Good φ ∧
    ∀ {a b}, Free a → Free b → rk (φ a ⊔ φ b) = theta a b x := by
  classical
  choose N _ φ g c using fun k : Finset (Pair L) × ℕ => exists_close x k.1 (Nat.one_div_pos_of_nat (n := k.2))
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop : Filter (Finset (Pair L) × ℕ))
  obtain ⟨M, _, Λ, _, ψ, gψ, e⟩ := exists_good_limit 𝒰 g
  obtain ⟨Ω, _, _, χ, gχ⟩ := exists_good_field M
  obtain ⟨j, sc, -⟩ := h.good gψ
  refine ⟨Ω, _, ‹_›, _, gχ.comp gψ, fun {a b} ha hb => ?_⟩
  suffices c : Close (ψ a) (ψ b) (theta a b x) 0 ⊥ ⊤ by
    obtain ⟨r, s, t⟩ := c.loose (loose (gψ.free ha)) (loose (gψ.free hb))
    rw [← r, ← gχ.rk_eq (sc.free_of_loose s), gχ.map_sup (gψ.free ha) (gψ.free hb) (sc.free_of_loose s) (sc.free_of_loose t)]; rfl
  let P := Families.supported N
  have lim {A B : ∀ k, (N k).Sub Unit} (p : P A) (q : P B) :
      Tendsto (fun k => onPiece (φ k a) (φ k b) (A k) (B k)) 𝒰 (𝓝 (onPiece (ψ a) (ψ b) (Λ.lim A) (Λ.lim B))) := by
    obtain ⟨T, t, oT⟩ := P.prod p q
    obtain ⟨S, s, oS⟩ := exists_on (a.prod b)
    obtain ⟨π, d⟩ := Site.exists_disjoint t s
    have f {N : Lin} [Sited N] {φ : Lax L N} (g : Good φ) {A B : N.Sub Unit} (o : On T (A.prod B)) :
        onPiece (φ a) (φ b) A B = exc (φ a ⊓ perm π B ⊔ φ b ⊓ perm π B) (perm π A) := by
      rw [← onPiece_perm π, onPiece_of_indep]; simpa using On.indep (g.on oS) (On.image o π) d
    have r (X : L.Sub Unit) : P fun k => φ k X := (exists_on X).imp fun _ o => ⟨o.1, fun k => (g k).on o.2⟩
    rw [f gψ (Λ.lim_prod p q ▸ Λ.on_lim (P.prod p q) (.of_forall oT)), ← Λ.lim_perm π p, ← Λ.lim_perm π q, e, e]
    replace p := P.perm_mem π p; replace q := P.perm_mem π q
    rw [← Λ.lim_inf (r a) q, ← Λ.lim_inf (r b) q, ← Λ.lim_sup (P.inf (r a) q) (P.inf (r b) q)]
    exact (Λ.tendsto_excess₂ (P.sup (P.inf (r a) q) (P.inf (r b) q)) p).congr fun k => (f (g k) (oT k)).symm
  have small : Tendsto (fun k : Finset (Pair L) × ℕ => 1 / (k.2 + 1 : ℝ)) 𝒰 (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_snd.mono_left le)
  replace c := ((tendsto_fst.mono_left le).eventually (eventually_mem_finset ⟨a, b, ha, hb⟩)).mono fun k => c k _
  refine ⟨fun {A B} _ l _ => ?_, ?_⟩
  · obtain ⟨A, p, rfl⟩ := Λ.surjective A; obtain ⟨B, q, rfl⟩ := Λ.surjective B
    rw [← inf_eq_left.2 l, ← Λ.lim_inf p q]
    exact le_of_tendsto_of_tendsto ((small.const_sub _).mul ((Λ.tendsto_rk q).sub (Λ.tendsto_rk (P.inf p q)))) (lim (P.inf p q) q)
      (c.mono fun k c => c.low bot_le inf_le_right le_top)
  · simpa using le_of_tendsto_of_tendsto (lim P.bot P.top) (small.const_add (theta a b x)) (c.mono fun k c => by simpa using c.high)

end GaussianFoundations.Nullstellensatz.Spectrum
