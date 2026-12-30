import Gln.GaussianModel.Ramanujan.Lattice.Rational

noncomputable section

namespace RamanujanBound.Pair

open Module RamanujanBound.Lat
open scoped MatrixGroups

variable {F : Local} {k : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n : ℕ} {z w : Pair F k n} {A B A' B' : Lat F.O F.K n} {γ δ : SL(n, F.K)}

abbrev LiesOnComponent₂ (z : Pair F k n) (B : Lat F.O F.K n) : Prop := z.Between (B.scale 1) B

theorem iterate_frob_sup (a : ℕ) (L M : F.WLat k n) : frob^[a] (L ⊔ M) = frob^[a] L ⊔ frob^[a] M :=
  Function.Semiconj₂.iterate (f := frob) (op := (· ⊔ ·)) (fun _ _ => Lat.map_sup _) a L M

theorem scale_iterate_le (z : Pair F k n) (a : ℕ) : (frob^[a] z.upper).scale 1 ≤ z.lower := by
  have mono (a) : Monotone (frob^[a] : F.WLat k n → _) := .iterate (fun _ _ => (map_le_map _).2) a
  have comm (a b) : Function.Commute (frob^[a] : F.WLat k n → _) (scale b) := .iterate_left (fun _ => map_scale ..) a
  induction a with
  | zero => exact scale_le_of_succ z.le (by simp)
  | succ a ih =>
    by_contra h
    let T (L : F.WLat k n) := (frob^[a + 1] L).scale 1
    have sup (L M) : T (L ⊔ M) = T L ⊔ T M := by rw [← scale_sup, ← iterate_frob_sup]
    have low : T z.lower ≤ z.lower := (scale_le_scale.2 (mono a z.frob_le)).trans ih
    have up : z.lower ⊔ T z.upper = z.upper := sup_eq_of_level z.le (le_trans
      (by simpa only [T, Function.iterate_succ_apply', map_scale] using (map_le_map (F.frobMap k)).2 ih) z.frob_le) (by simp) h
    obtain ⟨B, b⟩ := z.upper.exists_le_extend
    have all (j : ℕ) : z.upper ≤ z.lower ⊔ (B.extend k).scale j := by
      induction j with
      | zero => simpa using le_sup_of_le_right b
      | succ j l =>
        refine up.ge.trans (sup_le le_sup_left ((scale_le_scale.2 (mono _ l)).trans ((sup ..).trans_le (sup_le_sup low ?_))))
        simp only [T, (comm _ _).eq, Function.iterate_fixed (frob_extend B)]; simp
    obtain ⟨j, l⟩ := exists_scale_le (B.extend k) z.lower
    simpa using level_mono ((all j).trans (sup_le le_rfl l))

theorem exists_on (z : Pair F k n) : ∃ B, z.LiesOnComponent₂ B := by
  obtain ⟨M, ⟨u, l⟩, m⟩ := exists_maximal (P := fun M => z.upper ≤ M ∧ ∀ a, (frob^[a] M).scale 1 ≤ z.lower) ⟨le_rfl, z.scale_iterate_le⟩
    fun _ h => scale_le_iff.1 (h.2 0)
  obtain ⟨B, rfl⟩ := exists_extend <| left_eq_sup.1 <| m (M ⊔ M.frob) ⟨le_sup_of_le_left u, fun a => by
    rw [iterate_frob_sup, scale_sup]; exact sup_le (l a) (l (a + 1))⟩ le_sup_left
  exact ⟨B, by simpa using l 0, u⟩

theorem exists_stratum (z : Pair F k n) : ∃ A' B', ∀ A B, z.Between A B ↔ A ≤ A' ∧ B' ≤ B := by
  obtain ⟨C, a, b⟩ := z.exists_on
  obtain ⟨A', a, m⟩ := exists_maximal (P := fun A => A.extend k ≤ z.lower) a fun _ l => (map_le_map _).1 ((l.trans z.le).trans b)
  obtain ⟨B', b, m'⟩ := exists_minimal (P := fun A => z.upper ≤ A.extend k) (l := 1) b fun _ l => by simpa using level_mono l
  exact ⟨A', B', fun A B => and_congr ⟨fun l => left_eq_sup.1 (m _ (by simpa using ⟨a, l⟩) le_sup_left), fun l => ((map_le_map _).2 l).trans a⟩
    ⟨fun l => inf_eq_left.1 (m' _ (by simpa using ⟨b, l⟩) inf_le_left), fun l => b.trans ((map_le_map _).2 l)⟩⟩

def bot (z : Pair F k n) : Lat F.O F.K n := z.exists_stratum.choose

def top (z : Pair F k n) : Lat F.O F.K n := z.exists_stratum.choose_spec.choose

theorem between_iff : z.Between A B ↔ A ≤ z.bot ∧ z.top ≤ B := z.exists_stratum.choose_spec.choose_spec A B

theorem between (z : Pair F k n) : z.Between z.bot z.top := between_iff.2 ⟨le_rfl, le_rfl⟩

theorem Between.mono (h : z.Between A B) (a : A' ≤ A) (b : B ≤ B') : z.Between A' B' := between_iff.2 ((between_iff.1 h).imp a.trans b.trans')

theorem between_sup_inf : z.Between (A ⊔ A') (B ⊓ B') ↔ z.Between A B ∧ z.Between A' B' := by simp [between_iff, and_and_and_comm]

theorem Between.le (h : z.Between A B) : A ≤ B := (map_le_map _).1 ((h.1.trans z.le).trans h.2)

theorem Between.level_le (h : z.Between A B) : A.level ≤ 0 := by simpa using level_mono h.1

theorem Between.le_level (h : z.Between A B) : 1 ≤ B.level := by simpa using level_mono h.2

theorem Between.on (h : z.Between A B) (l : B.scale 1 ≤ A) : z.LiesOnComponent₂ B := h.mono l le_rfl

theorem on_top (z : Pair F k n) : z.LiesOnComponent₂ z.top :=
  let ⟨_, h⟩ := z.exists_on; between_iff.2 ⟨(scale_le_scale.2 (between_iff.1 h).2).trans (between_iff.1 h).1, le_rfl⟩

theorem scale_top_le (z : Pair F k n) : z.top.scale 1 ≤ z.bot := (between_iff.1 z.on_top).1

theorem LiesOnComponent₂.scale_le (h : z.LiesOnComponent₂ A) (h' : z.LiesOnComponent₂ B) : A.scale 1 ≤ B := Between.le (z := z) ⟨h.1, h'.2⟩

theorem LiesOnComponent₂.level_mem (h : z.LiesOnComponent₂ B) : B.level ∈ Finset.Icc (1 : ℤ) n := Finset.mem_Icc.2 ⟨h.le_level, by simpa using h.level_le⟩

theorem LiesOnComponent₂.mem_Icc (h : z.LiesOnComponent₂ A) (h' : z.LiesOnComponent₂ B) : B ∈ Finset.Icc (A.scale 1) (A.scale (-1)) :=
  Finset.mem_Icc.2 ⟨h.scale_le h', scale_le_iff.1 (h'.scale_le h)⟩

theorem finite_on (z : Pair F k n) : {B | z.LiesOnComponent₂ B}.Finite := (Finset.finite_toSet _).subset fun _ => z.on_top.mem_Icc

@[simp] theorem between_smul : (γ • z).Between (γ • A) (γ • B) ↔ z.Between A B := by
  simp only [Between, sl_smul, extend_smul, lower_smul, upper_smul, Lat.smul_le_smul]

theorem _root_.RamanujanBound.Lat.sl_smul_scale {a : ℤ} : γ • A.scale a = (γ • A).scale a := smul_scale

@[simp] theorem _root_.RamanujanBound.Lat.sl_smul_le : γ • A ≤ γ • B ↔ A ≤ B := Lat.smul_le_smul

@[simp] theorem on_smul : (γ • z).LiesOnComponent₂ (γ • B) ↔ z.LiesOnComponent₂ B := by rw [LiesOnComponent₂, ← sl_smul_scale, between_smul]

theorem smul_between : (γ • z).Between A B ↔ z.Between (γ⁻¹ • A) (γ⁻¹ • B) := by rw [← between_smul (γ := γ⁻¹), inv_smul_smul]

theorem smul_on : (γ • z).LiesOnComponent₂ B ↔ z.LiesOnComponent₂ (γ⁻¹ • B) := by rw [← on_smul (γ := γ⁻¹), inv_smul_smul]

@[simp] theorem top_smul : (γ • z).top = γ • z.top :=
  le_antisymm (between_iff.1 (between_smul.2 z.between)).2 (by simpa using (sl_smul_le (γ := γ)).2 (between_iff.1 (smul_between.1 (γ • z).between)).2)

@[simp] theorem bot_smul : (γ • z).bot = γ • z.bot :=
  ge_antisymm (between_iff.1 (between_smul.2 z.between)).1 (by simpa using (sl_smul_le (γ := γ)).2 (between_iff.1 (smul_between.1 (γ • z).between)).1)

def Near (z w : Pair F k n) : Prop := z.Between w.bot w.top

theorem Near.refl (z : Pair F k n) : z.Near z := z.between

theorem Near.between (h : z.Near w) (b : w.Between A B) : z.Between A B := Between.mono h (between_iff.1 b).1 (between_iff.1 b).2

theorem Near.trans {u : Pair F k n} (h : z.Near w) (h' : w.Near u) : z.Near u := h.between h'

theorem near_iff : z.Near w ↔ ∀ B, w.LiesOnComponent₂ B → z.LiesOnComponent₂ B :=
  ⟨fun h _ => h.between, fun h => ⟨by simpa using (h (w.bot.scale (-1)) (w.between.mono (by simp) (scale_le_iff.1 w.scale_top_le))).1, (h _ w.on_top).2⟩⟩

@[simp] theorem near_smul : (γ • z).Near (γ • w) ↔ z.Near w := by simp [Near]

section
variable {Γ : Subgroup SL(n, F.K)} [IsSmallLattice Γ]

theorem eq_one_of_on (g : γ ∈ Γ) (a : z.LiesOnComponent₂ A) (b : z.LiesOnComponent₂ B) (a' : w.LiesOnComponent₂ A) (b' : (γ • w).LiesOnComponent₂ B) : γ = 1 :=
  IsSmallLattice.small γ g A <| (scale_anti (by simp : (1 + 1 : ℤ) ≤ 4)).trans <| by
    rw [← scale_scale]; exact (scale_le_scale.2 (a.scale_le b)).trans (b'.scale_le (on_smul.2 a'))

theorem Near.eq_one (h : z.Near w) (g : γ ∈ Γ) (h' : z.Near (γ • w)) : γ = 1 :=
  eq_one_of_on g (h.between w.on_top) (h'.between (on_top _)) w.on_top (on_top _)

theorem LiesOnComponent₂.unique (h : (γ • z).LiesOnComponent₂ B) (h' : (δ • z).LiesOnComponent₂ B) (g : γ ∈ Γ) (d : δ ∈ Γ) : γ = δ :=
  mul_inv_eq_one.1 (eq_one_of_on (mul_mem g (inv_mem d)) h h h' (by simpa [mul_smul]))

variable (k Γ) in
theorem exists_components : ∃ S : Finset (Lat F.O F.K n), ∀ (z : Pair F k n) B, z.LiesOnComponent₂ B → ∃ γ ∈ Γ, γ • B ∈ S := by
  classical
  choose S h using IsSmallLattice.cocompact (Γ := Γ)
  exact ⟨(Finset.Icc (1 : ℤ) n).biUnion S, fun z B b => (h _ B rfl).imp fun _ g => ⟨g.1, Finset.mem_biUnion.2 ⟨_, b.level_mem, g.2⟩⟩⟩

end

@[simps] def ofSub (g : GL (Fin n) F.K) {U V : Submodule k (Fin n → k)} (l : U ≤ V) (f : ∀ v ∈ U, v ^ F.q ∈ V)
    (u : (g • std F.O F.K n).level + finrank k U = n) (v : finrank k V = finrank k U + 1) : Pair F k n where
  lower := .ofSub _ (F.extendGL k g) U
  upper := .ofSub _ (F.extendGL k g) V
  le := ofSub_le_ofSub.2 l
  frob_le := frob_ofSub_le.2 f
  level_lower := by rw [level_ofSub, ← extend_smul_std, level_map]; omega
  level_upper := by rw [level_ofSub, ← extend_smul_std, level_map]; omega

variable {g : GL (Fin n) F.K} {U V : Submodule k (Fin n → k)}

theorem on_iff_ofSub : z.LiesOnComponent₂ (g • std F.O F.K n) ↔ ∃ (U V : Submodule k (Fin n → k)) (l : U ≤ V) (f u v : _), ofSub g l f u v = z := by
  simp only [LiesOnComponent₂, Between, map_scale, extend_smul_std]
  refine ⟨fun ⟨a, b⟩ => ?_, by rintro ⟨U, V, l, f, u, v, rfl⟩; exact ⟨le_ofSub, ofSub_le⟩⟩
  obtain ⟨U, u⟩ := exists_ofSub k a (z.le.trans b)
  obtain ⟨V, v⟩ := exists_ofSub k (a.trans z.le) b
  have e := And.intro z.level_lower z.level_upper
  simp only [← u, ← v, level_ofSub, ← extend_smul_std, level_map] at e
  exact ⟨U, V, ofSub_le_ofSub.1 (u ▸ v ▸ z.le), frob_ofSub_le.1 (u ▸ v ▸ z.frob_le), by omega, by omega, Pair.ext u v⟩

theorem between_ofSub {l : U ≤ V} {f u v} {P Q : Submodule F.𝔽 (Fin n → F.𝔽)} : (ofSub g l f u v).Between (.ofSub _ g P) (.ofSub _ g Q) ↔
    .span k ((algebraMap F.𝔽 k ∘ ·) '' P) ≤ U ∧ V ≤ .span k ((algebraMap F.𝔽 k ∘ ·) '' Q) := by
  simp only [Between, extend_ofSub, ofSub_lower, ofSub_upper, ofSub_le_ofSub]

variable (k) in
@[simps] def rational (l : A ≤ B) (a : A.level = 0) (b : B.level = 1) : Pair F k n :=
  ⟨A.extend k, B.extend k, by simpa, by simpa, by simpa, by simpa⟩

@[simp] theorem between_rational {l : A ≤ B} {a b} : (rational k l a b).Between A' B' ↔ A' ≤ A ∧ B ≤ B' := by simp [Between]

theorem exists_rational (l : A ≤ B) (a : A.level ≤ 0) (b : 1 ≤ B.level) :
    ∃ A' B' : Lat F.O F.K n, A' ≤ B' ∧ A'.level = 0 ∧ B'.level = 1 ∧ A ≤ A' ∧ B' ≤ B := by
  obtain ⟨A', p, q, e⟩ := exists_level l a (by omega)
  obtain ⟨B', r, s, e'⟩ := exists_level q (by omega) b
  exact ⟨A', B', r, e, e', p, s⟩

variable (k) in
theorem exists_between (l : A ≤ B) (a : A.level ≤ 0) (b : 1 ≤ B.level) : ∃ z : Pair F k n, z.Between A B :=
  let ⟨_, _, l, a, b, h⟩ := exists_rational l a b; ⟨rational k l a b, between_rational.2 h⟩

theorem _root_.RamanujanBound.Lat.zigzag {P : Lat F.O F.K n → Prop} (e : A.level = B.level) (h : P A)
    (step : ∀ C D E, C ≤ D → E ≤ D → level C = B.level → level E = B.level → level D = B.level + 1 → P C → P E) : P B := by
  obtain ⟨_, ⟨C, h, e, rfl⟩, m⟩ := exists_maximal (P := fun I => ∃ C, P C ∧ C.level = B.level ∧ C ⊓ B = I) (B := B) ⟨A, h, e, rfl⟩
    fun _ ⟨_, h⟩ => h.2.2 ▸ inf_le_right
  by_cases l : B ≤ C
  · rwa [eq_of_level_le l e.le]
  obtain ⟨D, a, b, -, d⟩ := exists_step (left_lt_sup.2 l)
  obtain ⟨E, p, q, e'⟩ := exists_level (inf_le_left : D ⊓ B ≤ D) (level_mono inf_le_right) (by omega)
  have i := le_inf p inf_le_right
  have := level_mono (i.trans (m _ ⟨E, step C D E a q e e' (by omega) h, e', rfl⟩ ((inf_le_inf_right _ a).trans i)).ge)
  linarith [level_sup_add_inf C B, level_sup_add_inf D B, level_mono (sup_le b le_sup_right)]

theorem connected {P : Pair F k n → Prop} (step : ∀ B z w, LiesOnComponent₂ z B → LiesOnComponent₂ w B → P z → P w) (h : P z) : P w := by
  obtain ⟨A, B, l, a, b, p⟩ := exists_rational z.on_top.le z.on_top.level_le z.on_top.le_level
  obtain ⟨A', B', l', a', b', p'⟩ := exists_rational w.on_top.le w.on_top.level_le w.on_top.le_level
  have move {A B B' : Lat F.O F.K n} {l : A ≤ B} (l' : A ≤ B') {a b} (b') : P (rational k l a b) → P (rational k l' a b') := by
    refine step (A.scale (-1)) _ _ ?_ ?_ <;> simpa [← scale_le_iff] using scale_le_of_succ ‹_› (by omega)
  obtain ⟨_, _, _, _, h⟩ := zigzag (P := fun A => ∃ (B : _) (l : A ≤ B) (a b : _), P (rational k l a b)) (a.trans a'.symm)
    ⟨B, l, a, b, step _ _ _ z.on_top (between_rational.2 p) h⟩ fun C D E p q c e d ⟨_, _, _, _, h⟩ =>
      ⟨D, q, by omega, by omega, by
        refine step D _ _ ?_ ?_ (move p (by omega) h) <;> simpa using scale_le_of_succ ‹_› (by omega)⟩
  exact step _ _ _ (between_rational.2 p') w.on_top (move l' b' h)

end RamanujanBound.Pair
