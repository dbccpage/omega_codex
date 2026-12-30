import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Sections.LatticeCancellation
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Sections.Relations

noncomputable section
namespace SteinbergRankThree.Gauss.Sections
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {F E : Lin} [Tensor F] [Tensor E] [ValuedField E] {k : SubField F} {e : Maass.PPoint k E} {R S T : Set Site} {u δ ε η θ : ℝ}
  {X : LatticeSystem F E} {N A N' A' P B P' B' : F.Sub Unit} {M M' L L' : E.Mod Unit} {ι : Type} [Finite ι]

theorem exists_glue (h : latticeSystemMk N A M = latticeSystemMk P B L) (h' : latticeSystemMk N' A' M' = latticeSystemMk P' B' L')
    (o : On S N ∧ On S A ∧ Lies S M ∧ On Sᶜ N' ∧ On Sᶜ A' ∧ Lies Sᶜ M') (o' : On T P ∧ On T B ∧ Lies T L ∧ On Tᶜ P' ∧ On Tᶜ B' ∧ Lies Tᶜ L') :
    ∃ g, perm g N = P ∧ perm g A = B ∧ move g M = L ∧ perm g N' = P' ∧ perm g A' = B' ∧ move g M' = L' := by
  obtain ⟨g, rfl, rfl, rfl⟩ := latticeSystemMk_eq_iff.1 h
  obtain ⟨g', rfl, rfl, rfl⟩ := latticeSystemMk_eq_iff.1 h'
  obtain ⟨U, c, n, a, m⟩ := LatticeSystem.exists_sites N A M
  obtain ⟨U', c', n', a', m'⟩ := LatticeSystem.exists_sites N' A' M'
  simp only [on_perm, lies_move] at o'
  obtain ⟨v, q, q'⟩ := Site.exists_glue₂ (S := U ∩ (S ∩ g ⁻¹' T)) (T := U' ∩ (Sᶜ ∩ g' ⁻¹' Tᶜ)) (c.mono Set.inter_subset_left)
    (c'.mono Set.inter_subset_left) g g' (by grind) (by grind)
  refine ⟨v, On.congr ?_ q, On.congr ?_ q, Lies.congr ?_ q, On.congr ?_ q', On.congr ?_ q', Lies.congr ?_ q'⟩ <;>
    first | refine On.inter ‹_› (On.inter ?_ ?_) | refine Lies.inter ‹_› (Lies.inter ?_ ?_)
  all_goals tauto

variable [Complete F]

variable (e R u X) in
structure Space where
  (N A : F.Sub Unit)
  M : E.Mod Unit
  S : Set Site
  eq : latticeSystemMk N A M = X
  mem : k N
  le : M ≤ lat (e N)
  on_N : On S N
  on_A : On S A
  lies : Lies S M
  pos : 0 < u
  c : Cancel S (e (minimiser k (2 * u) N A)) (e N)
  subset : S ∪ c.new ⊆ R
  straight : Straight c M

theorem nonempty_space (inf : R.Infinite) (x : X.Good e) (p : 0 < u) (d : δ ∈ Set.Ioc 0 (1 / 6)) (h : IsLevel k u δ X.toSys) :
    Nonempty (Space e R u X) := by
  let v := (inf.natEmbedding _).trans (.subtype _)
  have i (a : ℕ) : (Set.range fun n => v (2 * n + a)).Infinite := Set.infinite_range_of_injective fun _ _ => by simp
  have s (a : ℕ) : (Set.range fun n => v (2 * n + a)) ⊆ R := Set.range_subset_iff.2 fun _ => Subtype.prop _
  obtain ⟨N, A, M, rfl, oN, oA, m⟩ : ∃ N A M, latticeSystemMk N A M = X ∧ let S := Set.range fun n => v (2 * n + 0); On S N ∧ On S A ∧ Lies S M := by
    obtain ⟨N, A, M, rfl⟩ := X.exists_rep
    obtain ⟨U, c, n, a, m⟩ := LatticeSystem.exists_sites N A M
    obtain ⟨g, -, f⟩ := Eigen.exists_perm_into Set.countable_empty c (i 0) (by simp)
    rw [Set.sdiff_empty] at f
    exact ⟨_, _, _, latticeSystemMk_perm g, on_perm.2 (On.mono n f), on_perm.2 (On.mono a f), lies_move.2 (Lies.mono m f)⟩
  obtain ⟨o, le, w⟩ := LatticeSystem.good_iff.1 x
  obtain ⟨n, -, r⟩ := Sys.over_sys.1 o
  have min := isMinimiser (Λ := 2 * u) n (by positivity) A
  obtain ⟨c, st, new⟩ := exists_straight_in (N := e N) (Set.countable_range _) (le.trans inf_le_right).within m
    (e.on min.mem (on_minimiser min.nonneg oN oA)) (le_antisymm (by simpa using span.mono le) (by obtain ⟨t, w⟩ := w; simpa using span.mono w))
    ((e.mono min.mem n min.le).lt_of_ne fun q => by
      have := (abs_le.1 (IsLevel.tight h n p d).1).1
      rw [excess_of_ge₂ min.le, ← e.rk_eq min.mem, q, e.rk_eq n] at this
      nlinarith [mul_pos p r, d.2]) (i 1) (by simp [Set.disjoint_range_iff]; omega)
  exact ⟨N, A, M, _, rfl, n, le, oN, oA, m, p, c, Set.union_subset (s 0) (new.trans (s 1)), st⟩

namespace Space
variable (s : Space e R u X) {Y : F.Sub ι}

def rel (Y : F.Sub ι) : F.Sub ι := minimiser k (2 * u) (s.N.pow ι) (s.A.pow ι ⊔ Y)

def size : ℝ := exc s.N (minimiser k (2 * u) s.N s.A)

theorem base : IsMinimiser k (2 * u) s.N s.A (minimiser k (2 * u) s.N s.A) := isMinimiser s.mem (by linarith [s.pos]) _

theorem min (Y : F.Sub ι) : IsMinimiser k (2 * u) (s.N.pow ι) (s.A.pow ι ⊔ Y) (s.rel Y) := isMinimiser (k.pow s.mem) s.base.nonneg _

theorem size_eq : rk (e s.N) - rk (e (minimiser k (2 * u) s.N s.A)) = s.size := by rw [e.rk_eq s.mem, e.rk_eq s.base.mem, size, excess_of_ge₂ s.base.le]

theorem size_pos : 0 < s.size := s.size_eq ▸ s.c.pos

theorem sites_R : On R s.N ∧ On R s.A ∧ Lies R s.M :=
  have l := Set.subset_union_left.trans s.subset; ⟨On.mono s.on_N l, On.mono s.on_A l, Lies.mono s.lies l⟩

theorem abs_size (d : δ ∈ Set.Ioc 0 (1 / 6)) (h : IsLevel k u δ X.toSys) : |s.size - u * exc s.N s.A| ≤ 3 * δ * (u * exc s.N s.A) :=
  (IsLevel.tight (by rwa [← s.eq] at h) s.mem s.pos d).1

theorem le_rel (Y : F.Sub ι) : (e (minimiser k (2 * u) s.N s.A)).pow ι ≤ e (s.rel Y) := by
  classical
  have := Fintype.ofFinite ι
  rw [← e.map_pow s.base.mem]
  refine e.mono (k.pow s.base.mem) (s.min Y).mem fun v m => ?_
  let f (i : ι) : Mat Unit ι := (Mat.pull fun j => if j = i then .inl () else .inr ()).comp (.inl : Mat Unit (Unit ⊕ Unit))
  have app (i) (x : Unit → F.M) : (f i).app x = Pi.single i (x ()) := by ext j; by_cases j = i <;> simp [f, *]
  have le (i) (Q : F.Sub Unit) : Q ≤ (Q.pow ι).comap (f i) := fun x m => by
    simp only [Lin.Sub.mem_comap, app, mem_pow]; intro j; by_cases j = i <;> simp [*]
  rw [← Finset.univ_sum_single v]
  refine sum_mem fun i _ => ?_
  simpa [app, rel] using minimiser_le_comap s.base.nonneg s.mem (k.pow s.mem) (le i _) ((le i s.A).trans (comap_mono _ (le_sup_left (b := Y)))) (mem_pow.1 m i)

theorem off_rel (o : On Rᶜ Y) : On s.c.newᶜ (e (s.rel Y)) := by
  have := s.on_N; have := s.on_A; have := s.subset; have := s.c.disjoint
  exact e.on (s.min Y).mem (on_minimiser s.base.nonneg (by sites) (by sites))

def matrixValuedPoint₂ : MatrixValuedPoint e R where
  toFun Y := s.c.down (e (s.rel Y))
  le_comap {_ _ _ _ f Y Z} _ _ l := by
    rw [← s.c.down_comap (s.le_rel Z)]
    exact s.c.down_mono (e.le_comap (s.min Y).mem (s.min Z).mem (minimiser_le_comap s.base.nonneg (k.pow s.mem) (k.pow s.mem) (pow_le_comap ..)
      (sup_le ((pow_le_comap ..).trans (comap_mono f le_sup_left)) (l.trans (comap_mono f le_sup_right)))))
  map_perm {_ _ Y g} _ f := by
    rw [s.c.perm_down fun t m => f t (s.subset m), ← e.map_perm g (s.min Y).mem, rel, rel, perm_minimiser s.base.nonneg (k.pow s.mem)]
    simp [On.fixed s.sites_R.1 f, On.fixed s.sites_R.2.1 f]
  const {ι _ Y} o y := by
    rw [← s.c.down_off (On.mono (e.on y o) (Set.compl_subset_compl.2 s.subset)), ← s.c.down_inf_source,
      ← e.map_inf_pow y s.mem (On.indep_compl s.sites_R.1 o).symm]
    have m := k.inf y (k.pow (κ := ι) s.mem)
    exact s.c.down_mono (e.mono m (s.min Y).mem (le_minimiser_of_le m (k.pow s.mem) s.base.nonneg inf_le_right (by order)))

theorem matr_eq_down_rel (Y : F.Sub ι) : s.matrixValuedPoint₂ Y = s.c.down (e (s.rel Y)) := rfl

theorem size_mul_corank_matr_eq_excess (o : On Rᶜ Y) : s.size * (Nat.card ι - rk (s.matrixValuedPoint₂ Y)) = exc (s.N.pow ι) (s.rel Y) := by
  have := s.size_pos
  rw [matr_eq_down_rel, s.c.rk_down_of_le (s.off_rel o) (s.le_rel Y) (e.map_pow (κ := ι) s.mem ▸ e.mono (s.min Y).mem (k.pow s.mem) (s.min Y).le), s.size_eq,
    mul_sub, mul_div_cancel₀ _ this.ne', ← s.size_eq, excess_of_ge₂ (s.min Y).le, e.rk_eq (s.min Y).mem, e.rk_eq s.mem, rk_pow]
  ring

theorem len_eq (a : On Rᶜ A) (m : Lies Rᶜ M) (l : Lies Rᶜ L) (w : M ≲ L) :
    len (s.M * M) (s.M * L ⊔ sub (e (s.rel A))) = s.size * len M (L ⊔ sub (s.matrixValuedPoint₂ A)) :=
  have i := Set.compl_subset_compl.2 s.subset
  s.size_eq ▸ s.straight (Lies.mono m i) (Lies.mono l i) w (s.off_rel a) (by simpa using s.le_rel A)

theorem gens_eq (a : On Rᶜ A) (m : Lies Rᶜ M) (l : Lies Rᶜ L) :
    gens (s.M * M) (s.M * L ⊔ sub (e (s.rel A))) = s.size * gens M (L ⊔ sub (s.matrixValuedPoint₂ A)) :=
  tendsto_nhds_unique (tendsto_gens ..) <| ((tendsto_gens ..).const_mul _).congr fun t => by
    have := s.sites_R.2.2
    rw [sup_right_comm, ← mul_div_assoc, ← s.len_eq a m (by sites) (by within), mul_sup_eq, mul_twist, sup_right_comm]

theorem stable (c : R.Countable) (d : δ ∈ Set.Ioc 0 (1 / 6)) (lv : IsLevel k u δ X.toSys) (e0 : 0 ≤ ε) (h : X.Stable e ε u (latticeSystemMk N A M))
    (n : On Rᶜ N) (a : On Rᶜ A) (m : Lies Rᶜ M) (w : M ≲ ball 0) : s.matrixValuedPoint₂.Stable (6 * ε) N (N ⊓ A) M := by
  obtain ⟨oN, oA, oM⟩ := s.sites_R
  obtain ⟨K, C, oC, mem, le, sh, r, h⟩ : ∃ K C, On Rᶜ C ∧ k K ∧ K ≤ s.N ⊓ N ∧ exc K (s.A ⊔ A) ≤ ε * exc s.N s.A ∧ rk C ≤ exc N A ∧
      gens (s.M * M) (s.M * (M ⊓ sub C) ⊔ sub (e K)) ≤ ε * u * exc s.N s.A := by
    obtain ⟨S, P, B, L, P', B', L', K, C, q', q, p, b, l, oC, p', b', l', mem, le, sh, r, h⟩ := h
    obtain ⟨g, rfl, rfl, rfl, e₁, e₂, e₃⟩ := exists_glue (T := Rᶜ) q (q'.trans s.eq.symm) ⟨p, b, l, p', b', l'⟩ ⟨n, a, m, by simpa using s.sites_R⟩
    obtain ⟨U, sU, cU, oC⟩ := On.exists_countable (On.image oC g)
    obtain ⟨V, cV, v⟩ := LatticeSystem.exists_sites (perm g P) (perm g B) (move g L)
    obtain ⟨f, fix, dis⟩ := exists_copy (S := (V ∪ U) \ R ∪ R \ U) (T := U ∩ R) (((cV.union cU).union c).mono (by grind)) (c.mono (by grind)) c (by grind)
    have one t (m : t ∈ V ∩ Rᶜ) := fix t (.inl ⟨.inl m.1, m.2⟩)
    have two t (m : t ∈ R ∩ g '' Sᶜ) := fix t (.inr ⟨m.1, fun h => (g.image_compl S ▸ m.2) (sU h)⟩)
    have E₁ := On.fixed (On.inter v.1 n) one; have E₂ := On.fixed (On.inter v.2.1 a) one; have E₃ := Lies.fixed (Lies.inter v.2.2 m) one
    have E₄ := On.fixed (On.inter oN (e₁ ▸ On.image p' g)) two; have E₅ := On.fixed (On.inter oA (e₂ ▸ On.image b' g)) two
    have E₆ := Lies.fixed (Lies.inter oM (e₃ ▸ Lies.image l' g)) two
    refine ⟨perm f (perm g K), perm f (perm g C), on_perm.2 (On.mono oC ?_), k.perm_mem _ (k.perm_mem _ mem), ?_⟩
    · intro t m; by_cases i : t ∈ R
      exacts [dis.notMem_of_mem_right ⟨t, ⟨m, i⟩, rfl⟩, by simpa [fix t (.inl ⟨.inr m, i⟩)]]
    rw [← gens_move g, ← gens_move f] at h
    rw [← E₁, ← E₂, ← E₃, ← E₄, ← E₅, ← E₆, ← e₁, ← e₂, ← e₃]
    simp only [← Hom.map_inf, ← Hom.map_sup, Emb.le_iff, Emb.excess_hom_eq]
    exact ⟨le, sh, by simpa, by rw [e.map_perm _ (k.perm_mem _ mem), e.map_perm _ mem]; convert h using 2 <;> simp⟩
  refine ⟨C, oC, by simpa using r, ?_⟩
  have b : exc (e K) (e (s.rel (N ⊓ A))) ≤ 2 * u * (ε * exc s.N s.A) := by
    have := s.pos
    grw [e.exc_value_le₂ mem (s.min _).mem, (s.min (N ⊓ A)).exc_le_mul_exc_sup mem (by simp; order), ← sh, ← Hulls.excess_inf_right_of_le₂ le (s.A ⊔ A), kernel_inf_sup oN oA n a]
    gcongr _ * exc _ ?_; simp only [pow_unit]; order
  have t := gens_sup_sub_le (Y := s.M * M) (Z := s.M * (M ⊓ sub C)) (e (s.rel (N ⊓ A))) (e K)
    ((smul_le_self (s.le.trans inf_le_right)).within.trans w) (by gcongr; exact inf_le_left)
  rw [s.gens_eq (by sites) m (by sites)] at t
  have := (abs_le.1 (s.abs_size d lv)).1; have := mul_nonneg s.pos.le (exc_nonneg s.N s.A)
  have z : u * exc s.N s.A ≤ 2 * s.size := by nlinarith [d.2]
  exact le_of_mul_le_mul_left (by nlinarith) s.size_pos

end Space
end SteinbergRankThree.Gauss.Sections
