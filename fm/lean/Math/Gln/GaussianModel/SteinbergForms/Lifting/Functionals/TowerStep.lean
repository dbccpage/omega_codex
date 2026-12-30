import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.NearlyExactFunctors

noncomputable section

namespace SteinbergForms.Lifting.Nets.Splitting
open CategoryTheory Limits RamanujanBound Finset Degrees Koszul
open ObjectProperty (homMk)

variable {ι ι₁ ι₂ κ κ₁ κ₂ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq κ₁] [DecidableEq κ₂] {n W : ℕ} {d₁ : (κ₁ → ℕ) →+ κ → ℕ}
  {d₂ : (κ₂ → ℕ) →+ κ → ℕ} {σ₁ : ι₁ → ι} {σ₂ : ι₂ → ι}

section
variable {A : Nets κ n} {A₁ : Nets κ₁ n} {A₂ : Nets κ₂ n} {S : ι → A.Parts} {S₁ : ι₁ → A₁.Parts} {S₂ : ι₂ → A₂.Parts} (s : Splitting S₁ S₂ S d₁ d₂ σ₁ σ₂)
  {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D] (Φ : TorsCat S₁ C ⥤ D) [Φ.Additive]

def after : TorsCat S C ⥤ TorsCat S₂ D where
  obj N := ⟨(s.curry N).map Φ, (s.tors_curry N).map Φ⟩
  map u := homMk ((Mod.mapFunctor _ Φ).map (s.curryMap u))
  map_id N := ObjectProperty.hom_ext _ (Mod.hom_ext fun b => (s.slice b ⋙ Φ).map_id N)
  map_comp u v := ObjectProperty.hom_ext _ (Mod.hom_ext fun b => (s.slice b ⋙ Φ).map_comp u v)

instance : (s.after Φ).Additive :=
  ⟨fun {_ _ u v} => ObjectProperty.hom_ext _ (Mod.hom_ext fun b => Φ.map_add (f := (s.slice b).map u) (g := (s.slice b).map v))⟩

end

variable [Fintype κ₁]

variable (n W d₁ d₂ σ₁ σ₂) in
structure Step where
  {A : Nets κ n}
  {A₁ : Nets κ₁ n}
  {A₂ : Nets κ₂ n}
  {S : ι → A.Parts}
  {S₁ : ι₁ → A₁.Parts}
  {S₂ : ι₂ → A₂.Parts}
  s : Splitting S₁ S₂ S d₁ d₂ σ₁ σ₂
  {C D : LenCat ℚ}
  Φ : TorsCat S₁ C ⥤ D
  [additive : Φ.Additive]
  {ν : Sides ι₁ κ₁}
  tower : IsTower ν W Φ

namespace Step
attribute [instance] additive

abbrev F (x : Step n W d₁ d₂ σ₁ σ₂) := x.s.after x.Φ

section
variable {x : ℕ → Step n W d₁ d₂ σ₁ σ₂} {N : ∀ i, TorsCat (x i).S (x i).C} {e : ℕ → ℝ}

theorem null (h : Null e fun i => (N i).obj) : Null e fun i => ((x i).F.obj (N i)).obj :=
  fun b => Null.exacts (N := fun i => ((x i).s.slice b).obj (N i)) (fun i => (x i).tower.1) fun _ => h _

theorem slice (h : Regular e fun i => (N i).obj) (b) : Regular e fun i => (((x i).s.slice b).obj (N i)).obj := h.res (fun i => (x i).s.left) _

theorem regular (h : Regular e fun i => (N i).obj) : Regular e fun i => ((x i).F.obj (N i)).obj := fun b k => by
  let M (i) := (x i).s.curry (N i)
  let a (j : ℕ) : κ₂ → ℕ := b + Pi.single k j
  refine .congr (.sum fun j _ => .congr ?_ fun i => gap_map (M i) (x i).Φ a ((x i).A₂.x k) j) fun i => ((M i).map (x i).Φ).homology_eq a _
  refine Regular.gap (d := fun i => (M i).diff a ((x i).A₂.x k)) (fun i => (x i).tower.1) (fun i j => congr(($((M i).diff_diff ((x i).A₂.isChain b k) j)).hom))
    (fun j => regular_iff.2 fun V => (((slice h (a j)).defect V).mul _).congr fun i => defect_of_ranks
      ((Mod.ranks_congr ((Tors (x i).S₁).ι.mapBiproduct fun _ : Face n j => (M i).obj (a j))).trans (Mod.ranks_sum ((M i).obj (a j)).obj (Face n j))) V)
    (fun j c => ?_) j
  let G (i) := (Tors (x i).S₁).ι ⋙ Mod.eval _ (x i).C c
  refine .congr ?_ fun i => (gap_map (M i) (G i) a ((x i).A₂.x k) j).symm
  refine (h.res (fun i => (x i).s.right) (d₁ c) b k).of_le (fun i => gap_nonneg (Mod.diff_diff _ ((x i).A₂.isChain b k)) j)
    fun i => (Mod.gap_le' _ ((x i).A₂.isChain b k) j).trans_eq ?_
  refine .trans ?_ (congrArg ((N i).obj.homology · fun t => (x i).s.right.φ ((x i).A₂.x k t)) (funext fun j => add_comm (d₂ (a j)) (d₁ c)))
  rw [Mod.homology_eq, Mod.homology_eq]
  exact sum_congr rfl fun j _ => congrArg (gap · j) <| funext fun j => congrArg (up · j) <| funext fun t =>
    (x i).s.curry_act (N i) (Forms.mem_hom ((x i).A₂.x_mem k t) (by simp [a, Pi.single_add, add_assoc])) c

end

variable [Fintype κ₂] (n W d₁ d₂ σ₁ σ₂)

theorem exists_size (V) : ∃ U : ℕ, ∀ (x : Step n W d₁ d₂ σ₁ σ₂) (N), x.A₂.size V (x.F.obj N).obj ≤ U * x.A.size U N.obj := by
  by_contra! h
  choose x N h using h
  obtain ⟨p, q⟩ := Tiny.of_lt (fun i U => (x i).A.size_nonneg U (N i).obj) (fun _ => size_mono _ _) h
  exact q ((null fun a => (exists_window a).elim fun U m => (p U).of_le (by simp) fun i => len_le_size _ _ m).size V)

theorem exists_defect (V) : ∃ U : ℕ, ∀ (x : Step n W d₁ d₂ σ₁ σ₂) (N),
    x.A₂.defect V (x.F.obj N).obj + ∑ b ∈ window κ₂ V, W * x.A₁.defect W ((x.s.slice b).obj N).obj ≤ U * x.A.defect U N.obj := by
  by_contra! h
  choose x N h using h
  obtain ⟨p, q⟩ := regular_of_lt h
  exact q (((regular p).defect V).add (.sum fun b _ => ((slice p b).defect W).mul W))

variable {n W d₁ d₂ σ₁ σ₂} in
theorem of_lt {x : ℕ → Step n W d₁ d₂ σ₁ σ₂} {M N P : ∀ i, TorsCat (x i).S (x i).C} {u : ∀ i, M i ⟶ N i} {v : ∀ i, N i ⟶ P i} {e : ℕ → ℝ}
    (s : ∀ i, Mod.IsShort (u i).hom (v i).hom) (h : ∀ i : ℕ, i * ((x i).A.defect i (M i).obj + (x i).A.defect i (P i).obj) < e i) :
    NearShort e (fun i => ((x i).F.map (u i)).hom) (fun i => ((x i).F.map (v i)).hom) ∧ (Regular e fun i => ((x i).F.obj (M i)).obj) ∧
      (Regular e fun i => ((x i).F.obj (P i)).obj) ∧ ¬Tiny e e := by
  obtain ⟨p, q⟩ := Tiny.of_lt (fun i U => add_nonneg ((x i).A.defect_nonneg U (M i).obj) ((x i).A.defect_nonneg U (P i).obj))
    (fun _ => (defect_mono _ _).add (defect_mono _ _)) h
  have a := regular_iff.2 fun U => (p U).of_le (fun i => defect_nonneg _ U (M i).obj) fun _ => le_add_of_nonneg_right (defect_nonneg ..)
  have b := regular_iff.2 fun U => (p U).of_le (fun i => defect_nonneg _ U (P i).obj) fun _ => le_add_of_nonneg_left (defect_nonneg ..)
  have s (c i) : Mod.IsShort (((x i).s.slice c).map (u i)).hom (((x i).s.slice c).map (v i)).hom := fun _ => s i _
  exact ⟨⟨fun i => Mod.hom_ext fun c => map_comp_zero (x i).Φ (s c i).zero, fun c => Regular.exacts (fun i => (x i).tower.1) (slice a c) (slice b c) (s c)⟩,
    regular a, regular b, q⟩

def sides (ν₁ : Sides ι₁ κ₁) (ν₂ : Sides ι₂ κ₂) : Sides ι κ :=
  fun p => ν₂ (p ∘ σ₂) ∘ₗ .pi fun b => ν₁ (p ∘ σ₁) ∘ₗ .funLeft ℝ ℝ (d₂ b + d₁ ·)

theorem exists_valid : ∃ U, ∀ (x : Step n W d₁ d₂ σ₁ σ₂) {ν} {F : x.A₂.Mod x.D → ℝ}, Valid x.S₂ ν W F → (∀ p f, |ν p f| ≤ W * ∑ b ∈ window κ₂ W, |f b|) →
    Valid x.S (sides d₁ d₂ σ₁ σ₂ x.ν ν) U (extend fun N => F (x.F.obj N).obj) := by
  obtain ⟨a, size⟩ := exists_size n W d₁ d₂ σ₁ σ₂ W
  obtain ⟨b, defect⟩ := exists_defect n W d₁ d₂ σ₁ σ₂ W
  obtain ⟨c, short⟩ : ∃ U : ℕ, ∀ (x : Step n W d₁ d₂ σ₁ σ₂) {F : x.A₂.Mod x.D → ℝ}, Adds x.S₂ W F → ∀ (M N P : TorsCat x.S x.C) (u : M ⟶ N) (v : N ⟶ P),
      Mod.IsShort u.hom v.hom → |F (x.F.obj N).obj - F (x.F.obj M).obj - F (x.F.obj P).obj| ≤ U * (x.A.defect U M.obj + x.A.defect U P.obj) := by
    by_contra! h
    choose x F f M N P u v s h using h
    obtain ⟨s, a, b, q⟩ := of_lt s h
    exact q (s.adds f a b (fun _ => ObjectProperty.FullSubcategory.property _) (fun _ => ObjectProperty.FullSubcategory.property _)
      fun _ => ObjectProperty.FullSubcategory.property _).abs
  refine ⟨W * a + a + (W * b + b) + c, fun x ν F f o => ⟨⟨fun {N} t => ?_, fun {M N P} t ⟨u, v, s⟩ => ?_⟩, fun {N p} t k => ?_⟩⟩
  · grw [extend_eq t, f.abs_le (x.F.obj _).2, size]; exact mul_size_le (by omega) N
  · obtain ⟨p, q⟩ := t.ext s.ext
    grw [extend_eq t, extend_eq p, extend_eq q, short x f.1 ⟨M, p⟩ ⟨N, t⟩ ⟨P, q⟩ (homMk u) (homMk v) s, mul_add, mul_add]
    exact add_le_add (defect_le (by omega) M) (defect_le (by omega) P)
  · rw [extend_eq t]
    have := f.side (p := p ∘ σ₂) (x.F.obj ⟨N, t⟩).2 fun i => kills_map (fun b d r m => x.s.curry_zero ⟨N, t⟩ (Forms.mem_hom (((x.S₂ i).isIdeal _).le d m))
      fun c => (x.s.keeps₂ i).kills (k _) c b d r m) x.Φ
    refine (abs_sub_le ..).trans ((add_le_add this (((ν _).map_sub .. ▸ o _ _).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun b _ =>
      x.tower.side (p := p ∘ σ₁) (N := (x.s.slice b).obj ⟨N, t⟩) fun i => (x.s.keeps₁ i).kills (k _) _) W.cast_nonneg))).trans ?_)
    grw [← mul_add, defect]; exact mul_defect_le (by omega) N

theorem exists_tower : ∃ U, ∀ (x : Step n W d₁ d₂ σ₁ σ₂) {ν} {E : LenCat ℚ} {Ψ : TorsCat x.S₂ x.D ⥤ E} [Ψ.Additive], IsTower ν W Ψ →
    (∀ p f, |ν p f| ≤ W * ∑ b ∈ window κ₂ W, |f b|) → IsTower (sides d₁ d₂ σ₁ σ₂ x.ν ν) U (x.F ⋙ Ψ) := by
  obtain ⟨a, valid⟩ := exists_valid n W d₁ d₂ σ₁ σ₂
  obtain ⟨b, short⟩ : ∃ U : ℕ, ∀ (x : Step n W d₁ d₂ σ₁ σ₂) {E : LenCat ℚ} {Ψ : TorsCat x.S₂ x.D ⥤ E} [Ψ.Additive], IsNearlyExact W Ψ →
      ∀ {M N P : TorsCat x.S x.C} {u : M ⟶ N} {v : N ⟶ P}, Mod.IsShort u.hom v.hom →
        shortError (Ψ.map (x.F.map u)) (Ψ.map (x.F.map v)) ≤ U * (x.A.defect U M.obj + x.A.defect U P.obj) := by
    by_contra! h
    choose x E Ψ _ f M N P u v s h using h
    obtain ⟨s, a, b, q⟩ := of_lt s h
    exact q (s.exacts f a b)
  refine ⟨a + b, fun x ν E Ψ _ h o => ?_⟩
  have v := (valid x h.valid o).mono (a.le_add_right b)
  have e (N : TorsCat x.S x.C) : extend (fun N => extend (fun N => len (Ψ.obj N)) (x.F.obj N).obj) N.obj = len ((x.F ⋙ Ψ).obj N) :=
    (extend_eq N.2).trans (extend_eq (x.F.obj N).2)
  exact ⟨⟨fun N => e N ▸ le_of_abs_le (v.abs_le N.2), fun s => (short x h.1 s).trans (by
    rw [mul_add, mul_add]; exact add_le_add (defect_le (by omega) _) (defect_le (by omega) _))⟩, fun {N _} k => e N ▸ v.side N.2 k⟩

theorem exists_long : ∃ U, ∀ (x : Step n W d₁ d₂ σ₁ σ₂) {F : x.A₂.Mod x.D → ℝ}, Chains W x.Φ → Adds x.S₂ W F → Long x.S₂ W F →
    Long x.S U (extend fun N => F (x.F.obj N).obj) := by
  obtain ⟨V, near⟩ := Long.near ι₂ κ₂ n W
  obtain ⟨U, defect⟩ := exists_defect n W d₁ d₂ σ₁ σ₂ V
  refine ⟨(W + 1) * V * U + U, fun x F c f l k N P t e => ?_⟩
  have : Nonempty (TorsCat x.S x.C) := ⟨_, t⟩
  have a (j) (l : j ≤ k) : ∃ X : TorsCat x.S x.C, N j = X.obj := ⟨⟨_, t.chain e j l⟩, rfl⟩
  have b (j) (l : j < k) : ∃ X : TorsCat x.S x.C, P j = X.obj := ⟨⟨_, ((t.chain e j l.le).ext (e j l)).1⟩, rfl⟩
  choose! X a using a
  choose! Y b using b
  have s (j) (l : j < k) : ∃ (u : Y j ⟶ X j) (v : X j ⟶ X (j + 1)), Mod.IsShort u.hom v.hom := by
    obtain ⟨u, v, s⟩ := a j l.le ▸ a _ l ▸ b j l ▸ e j l; exact ⟨homMk u, homMk v, s⟩
  choose! u v s using s
  have o (X : TorsCat x.S x.C) : extend (fun N => F (x.F.obj N).obj) X.obj = F (x.F.obj X).obj := extend_eq X.2
  simp +contextual only [a, b, mem_range, zero_le, le_refl, o, sum_congr (rfl : range k = _) fun j l => congrArg _ (b j (mem_range.1 l))]
  replace s (b j) (l : j < k) : Mod.IsShort ((x.s.slice b).map (u j)).hom ((x.s.slice b).map (v j)).hom := fun _ => s j l _
  refine (near f l (N := fun j => (x.F.obj (X j)).obj) (u := fun j => (x.F.map (u j)).hom) (v := fun j => (x.F.map (v j)).hom) (fun j => (x.F.obj _).2)
    (fun j => (x.F.obj _).2) fun j l => Mod.hom_ext fun b => map_comp_zero x.Φ (s b j l).zero).trans ?_
  have p := sum_le_sum (s := window κ₂ V) fun b _ => c k (fun j => (x.s.slice b).obj (X j)) _ _ _ (s b)
  have q := add_le_add (defect x (X k)) (sum_le_sum (s := range k) fun j _ => defect x (Y j))
  have r (N : x.A.Mod x.C) := mul_defect_le (le_refl ((W + 1) * V * U + U)) N
  rw [mul_add ((_ : ℕ) : ℝ) (x.A.defect ..), mul_sum (range k)]
  refine .trans ?_ (add_le_add (r _) (sum_le_sum fun _ _ => r _))
  rw [← mul_sum, ← mul_add, ← mul_assoc]; push_cast
  refine mul_le_mul_of_nonneg_left ((add_le_add le_rfl p).trans (le_of_eq_of_le ?_ q)) (by positivity)
  simp only [mul_add, mul_sum, sum_add_distrib, sum_comm (t := range k)]; ring

end SteinbergForms.Lifting.Nets.Splitting.Step
