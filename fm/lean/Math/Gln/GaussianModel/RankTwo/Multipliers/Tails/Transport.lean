import Gln.GaussianModel.RankTwo.Multipliers.Tails.JetProduct
import Gln.GaussianModel.RankTwo.Multipliers.Tails.QuotientDegree
import Gln.GaussianModel.RankTwo.Multipliers.Tails.KernelSteps
import Gln.GaussianModel.RankTwo.Multipliers.Tails.Defs

noncomputable section
namespace RankTwoForms.Tails
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Norms Lin.Sub Equiv Finset

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {p : Pt k F} {N A M B C P X : Ω.Sub Unit} {U : Set Site} {L T V Z G H Y Y' : Sys Ω} {J : Sys Ω → Sys Ω}
  {u v ε η θ : ℝ} {d j : ℕ} {E : Fin j → Ω.Sub Unit}

theorem excess_cut_le (b : Knife k V E) (x : IsCut k E (ε * exc N A) P N A) (y : IsCut k E (ε * exc M B) X M B) (exact : ((1 - V.rank) ^ j - ε) * exc N A ≤ exc P A)
    (i : Indep N X ∧ Indep A X ∧ Indep N M ∧ Indep A M ∧ Indep P M ∧ Indep N B ∧ Indep A B ∧ Indep P B) :
    exc (N ⊓ X) (A ⊔ B ⊔ P ⊓ M) ≤ 3 * ε * (exc N A * exc M B) := by
  have := Cut.indep_inf (s := univ) fun l _ => x.source l
  have := Cut.indep_inf (s := univ) fun l _ => x.kernel l
  have := Cut.indep_inf (s := univ) fun l _ => y.source l
  have := Cut.indep_inf (s := univ) fun l _ => y.kernel l
  have r := b.rk_inf univ
  have one := x.excess_le_of_isCut
  have two := y.excess_le_of_isCut
  generalize univ.inf E = K at *
  obtain ⟨_, _, _, _, _, _, _, _⟩ := i
  have le := excess_mono₃ (inf_le_inf_right (A ⊔ B ⊔ K) (sup_le (inf_le_inf_left N y.le) (inf_le_inf_right M x.le))) (le_refl (A ⊔ B))
  rw [Cut.excess_inf_left_of_le le_sup_left, Cut.excess_inf_left_of_le le_sup_left, Cut.excess_sup_of_indep₃ (N := N ⊓ M) (B := K) (by sites) (by sites), Cut.excess_inf_sup_of_indep (N := N) (M := M) (by sites), exc_sup_left_eq_add,
    Cut.excess_inf_sup_of_indep (N := P) (by sites), r, card_fin] at le
  have e₁ : exc (N ⊓ X) (A ⊔ B ⊔ K) = exc N A * exc X (B ⊔ K) := by rw [sup_assoc, Cut.excess_inf_sup_of_indep (by sites)]
  have e₂ : exc (P ⊓ M) (A ⊔ B ⊔ K) = exc P (A ⊔ K) * exc M B := by rw [sup_right_comm, Cut.excess_inf_sup_of_indep (by sites)]
  have := exc_nonneg N A
  have := exc_nonneg M B
  linear_combination le + excess_sup_le₂ (N ⊓ X) (P ⊓ M) (A ⊔ B ⊔ K) + e₁ + e₂ + exc N A * two + exc M B * (one + exact)

theorem sys_source_bot (N A : Ω.Sub Unit) : sys (sys N A).source ⊥ = sys N ⊥ := by
  obtain ⟨g, e, -⟩ := Sys.exists_perm N A; simpa [e] using sys_perm g N ⊥

theorem Pt.exists_fresh (p : Pt k F) (x : Y.Over k F) (c : U.Countable) :
    ∃ (S : Set Site) (N A a : _), sys N A = Y ∧ Basis k a N A ∧ S.Countable ∧ Disjoint U S ∧ On S N ∧ On S A ∧ On S a := by
  obtain ⟨N, A, S, s, _, _, _, rfl⟩ := Y.exists_off c
  obtain ⟨a, b, _⟩ := p.exists_basis (Sys.over_sys.1 x).1 (Sys.over_sys.1 x).2.1 c
  obtain ⟨T, t, _⟩ := Site.exists_large (eventually_on a)
  exact ⟨S ∪ T \ U, N, A, a, rfl, b, s.union (t.mono Set.sdiff_subset), by and_intros <;> sites⟩

theorem Pt.exists_cut (p : Pt k F) (h : Sys.IsCut k V j ε Y (sys N A)) (b : Knife k V E) (f : F A) (c : U.Countable) (n : ∀ l, Indep N (E l) := by apart)
    (a : ∀ l, Indep A (E l) := by apart) (oN : On Uᶜ N := by apart) (oA : On Uᶜ A := by apart) (oE : ∀ l, On Uᶜ (E l) := by apart) :
    ∃ P, IsCut k E (ε * exc N A) P N A ∧ Triv k P N A ∧ exc P A = Y.rank ∧ On Uᶜ P := by
  obtain ⟨C, cut, rfl⟩ := h.exists_on b n a
  obtain ⟨P, x, -⟩ := p.exists_basis cut.const f Set.countable_empty
  obtain ⟨g, e, o⟩ := exists_perm_off_family (X := Sum.elim ![N, A] E) c (by simp [*]) fun _ : Unit => P
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e
  have y := x.perm g
  have z := (cut.sub x.mem x.le).perm g
  simp only [e] at y z
  exact ⟨_, z, ⟨y.mem, z.le, y.eq⟩, by simp [y.eq, x.rk], o ()⟩

theorem Pt.Gives.exists_product {S T : Set Site} (h : p.Gives J) (x : (sys N A).Over k F) (y : (sys M B).Over k F) (s : S.Countable) (t : T.Countable)
    (o : Disjoint p.sites S ∧ Disjoint (p.sites ∪ S) T ∧ On S N ∧ On S A ∧ On T M ∧ On T B) :
    ∃ q : Pt k F, q.Gives (fun X => J (sys N A * X) * sys M B) ∧ q.sites = p.sites ∪ S ∪ T ∧ q.part = p.part ⊓ N ⊓ M ∧ q.mass = p.mass * exc N A * exc M B ∧
      (∀ D E, q.value D E = p.value (N ⊓ D) (A ⊔ E) ⊔ B) ∧ ∀ {ε} X, p.Gen ε (sys N A * X) → X.Over k F → q.Gen ε X :=
  let ⟨d, e, n, a, m, b⟩ := o
  ⟨_, (h.mul s d n a x).times t e m b y, rfl, rfl, rfl, fun _ _ => rfl, fun _ g o => (g.mul s d n a x o).times t e m b y⟩

theorem Rigid.exists_rig (h : Rigid k p.sites p.part p.value p.mass ε Z G H) (z : Z.Over k F) (o : H.Over k F) :
    ∃ S T U D E c W K K' R, Rig p ε S T U D E c W K K' R ∧ sys D E = Z ∧ sys W K = G ∧ sys W K' = H := by
  obtain ⟨T, D, E, W, K, K', R, ⟨rfl, rfl, rfl⟩, ⟨_, _, _, _, _, _, _⟩, ⟨q, kR, l⟩, span, null⟩ := h
  obtain ⟨U, u, _, _, _, _, _, _⟩ := Site.exists_large (p := fun U => On U D ∧ On U E ∧ On U W ∧ On U K ∧ On U K' ∧ On U R) (by simp [eventually_on])
  rw [Sys.over_sys] at z o
  obtain ⟨c, b, _⟩ := p.exists_basis z.1 z.2.1 (p.countable.union (u.mono (Set.sdiff_subset (t := T))))
  obtain ⟨U', u', _⟩ := Site.exists_large (eventually_on c)
  exact ⟨((U ∪ U') \ p.sites) \ (U \ T), (U \ T) \ p.sites, (U ∪ U') \ p.sites, D, E, c, W, K, K', R,
    ⟨⟨(u.union u').mono Set.sdiff_subset, by and_intros <;> sites⟩, ⟨z.1, z.2.1, b.mem, o.1, o.2.1, kR⟩, b, l, by simpa using span, by simpa using null, q⟩, rfl, rfl, rfl⟩

variable [Complete Ω] (h : Height k F) (r : k.Rich) (u0 : 0 ≤ u) (uv : u ≤ v)
include r u0 uv

theorem low_steps {N₁ A₁ N₀ A₀ : Ω.Sub Unit} {S₁ S₀ : Set Site} {a b c : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (le : ∀ Z Z', Z ≤ h.emb N₁ → Z' ≤ h.emb N₀ → On S₁ Z → On S₀ Z' →
      a * exc Z (h.emb A₁) + b * exc Z' (h.emb A₀) ≤ exc (Z ⊓ h.emb X ⊔ Z' ⊓ h.emb P) (h.emb A) + c)
    (m : k N ∧ k N₁ ∧ k N₀ ∧ k X ∧ k P ∧ F A ∧ F A₁ ∧ F A₀) (o : On S₁ N₁ ∧ On S₁ A₁ ∧ On S₁ᶜ X ∧ On S₀ N₀ ∧ On S₀ A₀ ∧ On S₀ᶜ P)
    (l₁ : N₁ ⊓ A₁ ⊓ X ≤ N ⊓ A) (l₀ : N₀ ⊓ A₀ ⊓ P ≤ N ⊓ A) :
    a * (low h v v N₁ A₁ - low h u v N₁ A₁) + b * (low h v v N₀ A₀ - low h u v N₀ A₀) ≤ low h v v N A - low h u v N A + c * v := by
  obtain ⟨n, n₁, n₀, kX, kP, f, f₁, f₀⟩ := m
  obtain ⟨oN₁, oA₁, oX, oN₀, oA₀, oP⟩ := o
  simp only [low, skewHt_self]
  refine (tail_le_of_steps (A := h.emb (N ⊓ A)) (c := c) u0 uv a0 b0 fun w w0 => ?_).trans (by linarith [mul_nonneg c0 u0])
  have step {N A} (n : k N) (f : F A) := exists_isStep w0 (u0.trans uv) (h.neutral n) (h.emb.mono (F.inf (h.le n) f) (h.le n) inf_le_left)
  have join {N' A' X S B} (n' : k N') (f' : F A') (x : k X) (oN : On S N') (oA : On S A') (oX : On Sᶜ X) (l : N' ⊓ A' ⊓ X ≤ N ⊓ A)
      (b : IsStep w v (h.emb (N ⊓ A)) B) : ∃ Z, IsStep w v (h.emb (N' ⊓ A')) Z ∧ Z ≤ h.emb N' ∧ On S Z ∧ exc Z (h.emb (N' ⊓ A')) ≤ exc Z (h.emb A') ∧
        IsStep w v (h.emb (N ⊓ A)) (Z ⊓ h.emb X ⊔ B) := by
    obtain ⟨Z, s, lZ, oZ⟩ := step n' f'
    replace oZ := oZ S (h.on (h.le n') oN) (h.on (F.inf (h.le n') f') (by sites))
    obtain ⟨Q, q, c, i⟩ := exists_compl (A := N' ⊓ A') r x (by sites)
    have g := F.inf (h.le n') f'
    refine ⟨Z, s, lZ, oZ, excess_le_of_inf (by rw [h.emb.map_inf (h.le n') f']; order), (s.inf (h.neutral x) (h.neutral q) (isCompl_emb h (h.le x) (h.le q) c)
      (h.indep g (h.le x) (by sites)) (h.indep g (h.le q) i) ⟨S, oZ, h.on (h.le x) oX⟩).sup b ?_⟩
    rwa [← h.emb.map_inf g (h.le x), h.emb.le_iff (F.inf g (h.le x)) (F.inf (h.le n) f)]
  obtain ⟨B, s, -⟩ := step n f
  obtain ⟨Z', s₀, lZ', oZ', e₀, s⟩ := join n₀ f₀ kP oN₀ oA₀ oP l₀ s
  obtain ⟨Z, s₁, lZ, oZ, e₁, s⟩ := join n₁ f₁ kX oN₁ oA₁ oX l₁ s
  refine ⟨_, _, _, s, s₁, s₀, ?_⟩
  linear_combination a * e₁ + b * e₀ + le Z Z' lZ lZ' oZ oZ' +
    excess_mono₃ (sup_le_sup_left (le_sup_left (a := Z' ⊓ h.emb P) (b := B)) (Z ⊓ h.emb X)) (h.emb.mono (F.inf (h.le n) f) f inf_le_right)

theorem Pt.tail_le_add_excess (gives : p.Gives J) (g₁ : p.Gen ε 1) (gV : p.Gen ε V) (gL : p.Gen ε (sys N A)) (g : p.Gen ε (sys N A * V.fill k)) (e0 : 0 ≤ ε)
    (b : Knife k V E) (cut : IsCut k E (ε * exc N A) P N A) (t : Triv k P N A) (thin : V.rank < 1) (short : j * V.rank ≤ 1 / 2)
    (exact : ((1 - V.rank) ^ j - ε) * exc N A ≤ exc P A) (kC : k C) (l : C ≤ p.part ⊓ N)
    (o : On p.sitesᶜ N ∧ On p.sitesᶜ A ∧ (∀ l, On p.sitesᶜ (E l)) ∧ On p.sitesᶜ P) :
    low h v v (C ⊔ p.part ⊓ P) (p.value N A) - low h u v (C ⊔ p.part ⊓ P) (p.value N A) + rk P * raw h u v (J 1) +
      exc N A * ((1 - 4 * ε) * (1 - (1 - V.rank) ^ j) * (raw h v v (J V) / V.rank) - 32 * v * ε * p.mass) ≤
        raw h v v (J (sys N A)) + 2 * v * exc C (p.value N A ⊔ p.part ⊓ P) := by
  obtain ⟨oN, oA, oE, oP⟩ := o
  have v0 := u0.trans uv
  have ⟨kN, fA, rN⟩ := Sys.over_sys.1 gL.over
  have kP := t.mem
  have chain := Pt.chain h r gives gV gL g v0 e0 oN oA b cut oE oP thin short exact
  rw [gives kN fA oN oA, Sys.one_def, gives k.top (Class.bot _) (by sites) (by sites), raw_sys_eq_low h (by member p) (by member p), raw_sys_eq_low h (by member p) (by member p),
    inf_top_eq, ← low_tensor h r u0 v0 (by member p) (by member p) kP (by apart)]
  have pieces := low_pieces h (A := p.value N A) v0 (by member p) (by member p) (by member p) (sup_le l (inf_le_inf_left _ t.le))
  rw [show p.value N A ⊔ (C ⊔ p.part ⊓ P) = p.value N A ⊔ p.part ⊓ P ⊔ C by order] at pieces
  have m₁ := (abs_le.1 (low_move h (N := p.part ⊓ N) (A := p.value N A ⊔ p.part ⊓ P) (A' := p.value N A ⊔ p.part ⊓ P ⊔ C) v0 v0 (by member p) (by member p)
    (by member p) (by order))).2
  rw [Cut.excess_sup_of_le₄ l] at m₁
  have m₂ := (abs_le.1 (low_move h (N := p.part ⊓ P) (A := p.value ⊤ ⊥) (A' := p.value N A) u0 v0 (by member p) (by member p) (by member p)
    (le_trans (by order) (p.value_one_le kN fA t.le)))).2
  have inj := g₁.inj_one gL t le_rfl bot_le
  simp only [bot_inf_eq, sup_bot_eq] at inj
  rw [Cut.excess_inf_of_indep (A := p.value ⊤ ⊥) (by apart) (by apart)] at m₂
  have := p.mass_pos
  linear_combination chain + pieces + m₁ + m₂ + (u + v) * inj + 2 * ε * p.mass * exc N A * uv +
    low_mono h (A := p.value N A) u0 v0 (by member p) (by member p) (by member p) (le_sup_right (a := C) (b := p.part ⊓ P))

set_option maxHeartbeats 600000 in
theorem Pt.transport (gives : p.Gives J) (g : p.Deep ε {1, L, T, Z, T * Z, T * Z * sys H.source ⊥, L * T, V, V.fill k} d) (η0 : 0 < η) (η1 : η ≤ 1) (e0 : 0 ≤ ε)
    (small : 1000 * ε ≤ η ^ 3) (deep : 64 ≤ d * η ^ 3) (rigid : Rigid k p.sites p.part p.value p.mass ε Z G H) (oG : G.Over k F) (oH : H.Over k F)
    (thin : V.rank < 1) (short : j * V.rank ≤ 1 / 2) (cutL : Sys.IsCut k V j ε Y L) (exact : ((1 - V.rank) ^ j - ε) * L.rank ≤ Y.rank)
    (cutT : Sys.IsCut k V j ε Y' (T * G)) (large : T.rank * (G.rank - (1 - θ) * H.rank + ε * H.size) ≤ Y'.rank) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) :
    letI f (X H : Sys Ω) (u) := raw h u v (J X * H) / (p.mass * X.rank * H.rank)
    ((1 - V.rank) ^ j - ε) * (θ * (f L 1 v - f L 1 u) + (1 - θ) * (f 1 1 v - f 1 1 u) + f T H u) + (1 - 4 * ε) * (1 - (1 - V.rank) ^ j) * f (T * V) H v ≤
      f (T * L) H v + 22 * η * v * (H.size / H.rank) := by
  have v0 := u0.trans uv
  have μ0 := p.mass_pos
  obtain ⟨S, S', U, D, E, c, W, K, K', R, rig, rfl, rfl, rfl⟩ := rigid.exists_rig (g.gen (by simp)).over oH
  rw [sys_source_bot] at g
  have ⟨cU, _, subS, _, _, _, _, _, _, _, _⟩ := rig.sites
  obtain ⟨S₁, N, A, a, rfl, x, s₁, _, _, _, _⟩ := p.exists_fresh (g.gen (X := L) (by simp)).over (p.countable.union cU)
  obtain ⟨S₂, M, B, b, rfl, y, s₂, _, oM, oB, _⟩ := p.exists_fresh (g.gen (X := T) (by simp)).over ((p.countable.union cU).union s₁)
  have gT := g.gen (X := sys M B) (by simp)
  have oL := (g.gen (X := sys N A) (by simp)).over
  have oV := (g.gen (X := V) (by simp)).over
  have ⟨kN, fA, rN⟩ := Sys.over_sys.1 oL
  have ⟨kM, fB, rM⟩ := Sys.over_sys.1 gT.over
  have ⟨kW, fK', rH⟩ := Sys.over_sys.1 oH
  have fK := (Sys.over_sys.1 oG).2.1
  have rW := rH.trans_le (excess_le_rk₂ ..)
  obtain ⟨Q, knife, _⟩ : ∃ Q : Fin j → _, Knife k V Q ∧ ∀ l, On (p.sites ∪ U ∪ S₁ ∪ S₂)ᶜ (Q l) := by
    obtain ⟨Q, b, -⟩ := exists_knife (Fin j) r oV.source (fun _ : Unit => ⊤)
    obtain ⟨g, -, o⟩ := exists_perm_off_family (X := fun _ : Unit => (⊤ : Ω.Sub Unit)) (((p.countable.union cU).union s₁).union s₂) (by simp) Q
    exact ⟨_, ⟨fun l => by simp [← b.copy l, ← sys_perm g ⊤ (Q l)], by simp [b.rk_eq], fun l m n => (b.indep l m n).perm g⟩, o⟩
  rw [Cut.sys_mul (by apart)] at cutT
  obtain ⟨P, cP, tP, eP, _⟩ := p.exists_cut cutL knife fA ((p.countable.union cU).union s₂)
  obtain ⟨X, cX, ⟨kX, lX, -⟩, eX, _⟩ := p.exists_cut cutT knife (by member p) ((p.countable.union (cU.mono subS)).union s₁)
  have ⟨kP, lP, rP⟩ := tP
  simp only [Sys.rank_sys, Sys.size_sys, ← eP, ← eX] at exact large
  have share : rk P ≤ exc N A := rP ▸ excess_mono₃ lP le_rfl
  have P0 := rk_nonneg P
  have := exc_nonneg W K
  have := sub_nonneg.2 θ1
  have steps := low_steps h r u0 uv (N := p.part ⊓ (N ⊓ X) ⊔ p.part ⊓ M ⊓ W ⊓ P) (A := p.value (N ⊓ M) (A ⊔ B) ⊔ K') (N₁ := p.part ⊓ N) (A₁ := p.value N A) (N₀ := p.part)
    (A₀ := p.value ⊤ ⊥) (X := X) (P := P ⊓ M ⊓ W) (S₁ := p.sites ∪ S₁) (S₀ := p.sites) (a := θ * rk P * exc M B * exc W K' / exc N A)
    (b := (1 - θ) * rk P * exc M B * exc W K') (c := 21 * η * p.mass * exc N A * exc M B * rk W) (by positivity) (by positivity) (by positivity)
    (fun Z Z' l l' oZ oZ' => sub_le_iff_le_add.1 <| le_trans (le_of_eq (by field_simp)) <| rig.le_image (α := θ * (rk P / exc N A) * exc W K' / rk W)
      (β := (1 - θ) * (rk P / exc N A) * exc W K' / rk W) h.emb g η0 η1 e0 small deep (by simp) (by simp) (by simp) (by simp) x y tP kX lX
      ⟨s₁, s₂, by and_intros <;> apart⟩ (by positivity) (by positivity)
      (by grw [(div_le_one rN).2 share, ← large]; exact le_of_eq (by field_simp; ring)) (le_of_eq (by field_simp; ring)) l l' oZ oZ')
    (by and_intros <;> member p) (by and_intros <;> apart) (by have := p.value_le kN fA kM fB (lX.trans inf_le_left); order)
    (by have := p.value_one_le (B := A ⊔ B) (k.inf kN kM) (by member p) (inf_le_inf_right M lP); order)
  have inside := rig.excess_le_of_generic_product (N := N ⊓ M) (A := A ⊔ B) (C := N ⊓ X) (C' := P ⊓ (M ⊓ W)) (by rw [← Cut.sys_mul (by apart)]; exact g.gen (by simp))
    (by rw [← Cut.sys_mul (by apart)]; exact g.two (by simp) (by simp))
    (by rw [← Cut.sys_mul (by apart), mul_assoc (sys N A), mul_assoc (sys N A)]; exact g.two (by simp) (by simp)) e0 (by member p) (by member p) (by order) (by order)
  grw [sup_assoc A, excess_cut_le knife cP cX exact (by and_intros <;> apart), Cut.excess_inf_sup_of_indep (N := M) (by apart), Cut.excess_inf_sup_of_indep (N := N) (by apart),
    excess_le_rk₂ W K, show p.part ⊓ (P ⊓ (M ⊓ W)) = p.part ⊓ M ⊓ W ⊓ P by order] at inside
  obtain ⟨q, gives', sites, part, mass, value, gen⟩ := gives.exists_product (S := S₂) (T := U) gT.over oH s₂ cU (by and_intros <;> apart)
  have roof := Pt.tail_le_add_excess h r u0 uv (C := p.part ⊓ (N ⊓ X)) gives' (gen _ (by rwa [mul_one]) .one) (gen _ (g.two (by simp) (by simp)) oV) (gen _ (g.two (by simp) (by simp)) oL)
    (gen _ (by rw [← mul_assoc, mul_comm (sys M B)]; exact g.two (by simp) (by simp)) (oL.mul (Norms.over_fill p.le r oV))) e0 knife cP tP thin short exact
    (by member p) (by rw [part]; order) (by rw [sites]; clear sites; and_intros <;> apart)
  simp only [part, mass, value, inf_comm M N, sup_comm B A, mul_one] at roof
  have e₁ (u) : raw h u v (J (sys N A)) = low h u v (p.part ⊓ N) (p.value N A) := by rw [gives kN fA (by apart) (by apart), raw_sys_eq_low h (by member p) (by member p)]
  have e₀ (u) : raw h u v (J 1) = low h u v p.part (p.value ⊤ ⊥) := by
    rw [Sys.one_def, gives k.top (Class.bot _) (by apart) (by apart), inf_top_eq, raw_sys_eq_low h (by member p) (by member p)]
  have pos (X) : 0 ≤ raw h v v X - raw h u v X := sub_nonneg.2 (skewHt_mono u0 v0 uv le_rfl _)
  have pos' (X) : 0 ≤ raw h u v X := skewHt_nonneg u0 v0 _
  simp only [← e₁, ← e₀] at steps
  simp only [mul_one, Sys.rank_one, Sys.rank_mul, Sys.rank_sys, Sys.size_sys, ← sub_div]
  have ρ0 := oV.pos
  have ε1 : 54 * ε ≤ η := by linarith only [pow_le_of_le_one η0.le η1 three_ne_zero, small, e0]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right ((le_div_iff₀ rN).2 (rP ▸ exact)) ?_) le_rfl) ?_
  · have := pos (J (sys N A)); have := pos (J 1); have := pos' (J (sys M B) * sys W K'); positivity
  refine le_of_mul_le_mul_left ?_ (show 0 < p.mass * exc N A * exc M B * exc W K' by positivity)
  linear_combination (norm := (apply le_of_eq; field_simp; ring)) steps + roof + 2 * v * inside +
    v * p.mass * exc N A * exc M B * (rk W * ε1 + 32 * ε * excess_le_rk₂ W K')

end RankTwoForms.Tails
