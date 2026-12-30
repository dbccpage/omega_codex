import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Main

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.Sites
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Model Model.Over NearSectionPair
open Grand.Limit (Divisors)

variable {F P ρ : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ]
  {deg : ρ → Deg H} [Consts Y.C F] [Serves Y.C F] {o : Deg H} {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} (N : Sites T A) {k : Deg H → ℕ} (Z : Set Site)

local notation "𝐞" => emb (Up (Over.C Y)) (Up F)

theorem exists_outside {V Z : Set Site} (v : V.Countable) (J : Site ↪ Site) (c : (J ⁻¹' Z).Countable) : ∃ g : 𝔖, (∀ t ∈ Z, g t = t) ∧ ∀ t ∈ V, t ∉ Z → g t ∈ Set.range J := by
  obtain ⟨K, d⟩ := exists_avoid (c.union (v.preimage J.injective))
  obtain ⟨g, -, e, fix⟩ := exists_involution (f := fun t : ↥(V \ Z) => t) (g := fun t => J (K t)) Subtype.val_injective ((K.trans J).injective.comp Subtype.val_injective)
    fun a b e => d.notMem_of_mem_left ⟨b, rfl⟩ (.inr (Set.mem_of_eq_of_mem (s := V) e.symm a.2.1))
  exact ⟨g, fun t m => fix t fun a => ⟨fun e => a.2.2 (e ▸ m), fun e => d.notMem_of_mem_left ⟨a, rfl⟩ (.inl (Set.mem_of_eq_of_mem (s := Z) e m))⟩, fun t m n => ⟨_, (e ⟨t, m, n⟩).1.symm⟩⟩

omit [Serves Y.C F] in
theorem commute_sec {𝒪 a b k l s} {c : Up Y.C} (U : T.Sited L 𝒪 a k) (V : T.Sited L 𝒪 b l) (h : T.IsFree a b s) (o : Lies T.reservedᶜ c) (e : Commute (emb Y.flat.C Y.flat.Fn c) (Y.seq s))
    (i j) : Commute (𝐞 c) (sec U V s i j) := by
  obtain ⟨t, free, val⟩ := exists_const (T := T) o
  have k := (sec_mul U V V h (free b) ((free b).mul h) rfl).trans (sec_mul U U V (free a) h ((free b).mul h) (by rw [RingHom.map_mul, RingHom.map_mul, val]; exact e)).symm
  rw [sec_const _ (free a) val, sec_const _ (free b) val, Matrix.smul_mul, show 𝐞 c • U.one = U.one * .diagonal fun _ => 𝐞 c from
    Matrix.ext fun i j => by rw [Matrix.mul_diagonal]; exact commute_off (K := Up Y.C) o ((𝐞).lies_iff.2 (U.lies_P i j)), ← Matrix.mul_assoc, sec_eq _ _ h, one_mat, mat_one, ← sec_eq] at k
  exact (congrFun₂ k i j).trans (Matrix.mul_diagonal ..)

def constant : Up Y.C →+* Op A.L := (RingEquiv.ofLeftInverse (f := A.ι.toRingHom) (Function.leftInverse_invFun A.ι.injective)).symm.toRingHom.comp ((N.Φ.comp (𝐞).toRingHom).codRestrict _ N.const)

omit [Serves Y.C F] in
theorem ι_constant (c) : A.ι (N.constant c) = N.Φ (𝐞 c) := Function.invFun_eq (N.const c)

variable {N Z} {R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (k a)} (G : (inner R).Folding deg)

theorem exists_conj (inj : Injects R) (sub : T.reserved ⊆ Z) (free : Disjoint (.range T.free) Z) (off : ∀ c, Lies Zᶜ c → Lies B.rowsᶜ (N.constant c)) {x}
    (m : x ∈ AddSubgroup.closure {y | ∃ a ∈ polar G, ∃ b c, Lies Zᶜ b ∧ Lies Zᶜ c ∧ N.constant b * a * N.constant c = y}) : ∃ y ∈ polar G, ∃ a b, N.constant a * y * N.constant b = x := by
  let Good (E : Set (Op A.L)) (x : Op A.L) := ∃ (U V : Set Site) (C : Set (Up Y.C)), U.Countable ∧ V.Countable ∧ C.Countable ∧ ∀ (θ : (Up Y.C)ˣ) (g : 𝔖), Lies (Z ∪ U ∩ .range T.free)ᶜ θ.1 →
    (∀ c ∈ C, θ * c = g • c * θ) → g '' (V \ Z) ⊆ .range T.free → ConjAct.toConjAct (θ.map N.constant.toMonoidHom) • x ∈ E
  have two {D E K} {x y z : Op A.L} (h : ∀ u : ConjAct (Op A.L)ˣ, u • x ∈ (D : Set _) → u • y ∈ (E : Set _) → u • z ∈ (K : Set _)) : Good D x → Good E y → Good K z :=
      fun ⟨_, _, _, a, b, c, p⟩ ⟨_, _, _, i, j, k, q⟩ => ⟨_, _, _, a.union i, b.union j, c.union k, fun θ g o e l => h _
        (p θ g (o.mono (by gcongr; simp)) (e · <| .inl ·) (.trans (by gcongr; simp) l)) (q θ g (o.mono (by gcongr; simp)) (e · <| .inr ·) (.trans (by gcongr; simp) l))⟩
  have middle {x} (m : x ∈ polar G) : Good (polar G) x := by
      obtain ⟨s, e⟩ := id m
      obtain ⟨U, le, count, on⟩ := (lies_pi.2 fun i => lies_pi.2 fun j => lies_move T.free (Nominal.lies (s i j))).exists_countable
      refine ⟨U, ∅, ∅, count, by simp, by simp, fun θ _ l _ _ => Set.mem_of_eq_of_mem ((Units.mul_inv_eq_iff_eq_mul _).2 ?_) m⟩
      have rows {x} (h : Lies B.rows x) : Commute (N.constant θ) x := .symm (Apart.commute ⟨_, h, off _ (l.mono (by simp))⟩)
      have res {x : Up Y.C} (h : Lies T.reserved x) : Commute (𝐞 θ) (𝐞 x) := .map (.symm (Apart.commute ⟨_, h.mono (sub.trans Set.subset_union_left), l⟩)) _
      have mul {l m n : ℕ} {x : Matrix (Fin l) (Fin m) (Up F)} {y : Matrix (Fin m) (Fin n) (Up F)} (a : ∀ i j, Commute (𝐞 θ) (x i j)) (b : ∀ i j, Commute (𝐞 θ) (y i j)) (i j) :
          Commute (𝐞 θ) ((x * y) i j) := by rw [Matrix.mul_apply]; exact .sum_right _ _ _ fun _ _ => (a ..).mul_right (b ..)
      have act {a b s} (k : Joins a b s) (on : Lies U (QuaternionForms.move T.free s)) (p q) : Commute (N.constant θ) ((inner R).act a b s p q) := .of_map A.ι.injective <| by
        rw [ι_constant, show A.ι _ = N.Φ _ from congrFun₂ (ι_act R k) p q]
        refine .map (mul (mul (fun _ _ => res (Row.lies ..).1) fun i j => ?_) (fun _ _ => res (Row.lies ..).2.1) p q) N.Φ
        exact commute_sec _ _ (k.isFree T o) (l.mono (Set.compl_subset_compl.2 (sub.trans Set.subset_union_left))) (commute_off (K := Y.flat.C) l
          ((on.of fun g e => by rw [← seq_smul, e]).mono fun t m => .inr ⟨m, Set.image_subset_range _ _ (le m)⟩)) i j
      exact G.commute_of_tiles (fun i => inj _ (G.isConvex i)) e (fun _ => rows) (fun i j => act (e i j).1 ((on.apply i).apply j)) fun i =>
        act (G.joins_pole (T.isConvex zero_le_one) (T.nonneg zero_le_one) i) ((lies_move _ (.of_fixed (S := ∅) smul_one)).mono (by simp))
  have const {c} (o : Lies Zᶜ c) : Good G.fold.range (N.constant c) := by
    obtain ⟨V, le, count, on⟩ := Lies.exists_countable o
    refine ⟨∅, V, {c}, by simp, count, by simp, fun θ g _ e l => ?_⟩
    obtain ⟨t, -, k⟩ := exists_moved (((on.mono (T := V \ Z) fun _ m => ⟨m, le m⟩).image g).mono (l.trans Set.image_univ.ge))
    refine Set.mem_of_eq_of_mem (A.ι.injective (.trans ?_ (N.ι_κ t).symm)) (G.const_mem (c := QuaternionForms.move N.site t)
      (N.κ.lies_iff.2 ((lies_move _ (Nominal.lies t)).mono (Set.image_univ.trans N.range_site).le)))
    refine .trans (congrArg A.ι ?_) (N.ι_constant (QuaternionForms.move T.free t))
    rw [k, θ.eq_mul_inv_iff_mul_eq.2 (e c rfl).symm, map_mul, map_mul]; rfl
  have key : Good (polar G) x := by
    refine AddSubgroup.closure_induction ?_ (middle (zero_mem _)) (fun x y _ _ => two fun u => smul_add u x y ▸ (polar G).add_mem) (fun x _ p => two (fun u _ => smul_neg u x ▸ (polar G).neg_mem) p p) m
    rintro _ ⟨a, m, b, c, p, q, rfl⟩
    exact two (D := polar G) (E := G.fold.range) (x := N.constant b * a) (y := N.constant c) (fun u ⟨_, h⟩ ⟨s, e⟩ => by rw [smul_mul', ← e]; exact ⟨_, h.mul_fold s⟩)
      (two (D := G.fold.range) (E := polar G) (x := N.constant b) (y := a) (fun u ⟨s, e⟩ ⟨_, h⟩ => by rw [smul_mul', ← e]; exact ⟨_, Inner.Folding.IsPolar.fold_mul (T.isConvex zero_le_one) (T.nonneg zero_le_one) h s⟩) (const p) (middle m)) (const q)
  obtain ⟨U, V, C, u, v, c, h⟩ := key
  obtain ⟨g, fix, l⟩ := exists_outside (Z := Z ∪ U ∩ .range T.free) v T.free (.mono (fun t m => m.resolve_left (free.notMem_of_mem_left ⟨t, rfl⟩) |>.1) (u.preimage T.free.injective))
  obtain ⟨J, d⟩ := exists_avoid (u.preimage T.free.injective)
  obtain ⟨_, ⟨θ, rfl⟩, o, e⟩ := exists_swap (Up Y.C) (J := J.trans T.free) (Set.disjoint_left.2 (by
    rintro _ ⟨t, rfl⟩ (m | m); exacts [free.notMem_of_mem_left ⟨_, rfl⟩ m, d.notMem_of_mem_left ⟨t, rfl⟩ m.1])) fix (c.image 𝐞)
  have k := h θ g o (fun c m => (𝐞).injective (by simpa only [map_mul, map_smul] using e _ ⟨c, m, rfl⟩)) (Set.image_subset_iff.2 fun t m =>
    (em (t ∈ U ∩ .range T.free)).elim (fun k => (fix t (.inr k)).symm.subst (motive := (· ∈ Set.range T.free)) k.2) fun n => l t m.1 (·.elim m.2 n))
  exact ⟨_, k, θ⁻¹.1, θ, inv_smul_smul (ConjAct.toConjAct (θ.map N.constant.toMonoidHom)) x⟩

end FormsAsCovers.Summit.Prime.Yoneda.Sites
