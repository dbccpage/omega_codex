import Gln.GaussianModel.Varieties.Descent.Spins
import Gln.GaussianModel.Varieties.Descent.HiddenVectorRationality
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
variable {F F' R κ : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] [RamanujanBound.IsHard (lin R)] [AlgClosed R]
  {S : Blocks} [Nonempty S.ι] {γ : Germs F R} {γ' : Germs F' R} {K : Smoother R S} {v : Window R S γ.n} {A : Arm γ K v} {E : Extension γ γ'} {Z : RamanujanBound.Variety Qbar} [Embedded Z S]
  {P G : Λ (Z.prod Z) γ'} {p w : Λ Z γ'} {T : RationalSpanningFamily κ A E Z} {M : State A E}
local notation "𝕍" => UltraPower R γ'.filter

variable (T M P w) in
structure Imitation : Prop where
  box {m m' x x'} : m ⫫ m' → HasClass γ' Z (K.a + K.centre) dual m x → HasClass γ' Z (K.a + K.centre) dual m' x' → HasClass γ' (Z.prod Z) T.a₀ dual₂ (Sum.elim m m') (Λ.box x x')
  one (i g) : ∃ x, HasClass γ' Z (K.a + K.centre) dual ((M.slot i g).data ⊤) x ∧ ∀ y ∈ γ'.rational Z, Λ.dot x y = Λ.dot w y
  two {i j} {a l l' : Frame} : i ≠ j → a ⫫ l → a ⫫ l' → l ⫫ l' → T.Sees (M.slot i (M.put a l)) (M.slot j (M.put a l')) ⊤ P
  mem : P ∈ γ'.rational _
  symm : Λ.transpose P = P
  square : ∀ t ∈ γ'.rational _, Λ.dot P t = Λ.dot (Λ.box w w) t

theorem State.sites_eq {i a l} (d : a ⫫ l) : (M.slot i (M.put a l)).home = .range a ∧ (M.slot i (M.put a l)).g '' .range A.frame = .range l := by
  simp only [slot, Frame.image_range, M.placement_smul_eq d, and_self]

omit [RamanujanBound.IsHard (lin R)] [AlgClosed R] [Nonempty S.ι] in
theorem Compatible.disjoint_sites {ν} {s : ν → Slot A E} (h : Compatible s) {i j} (n : i ≠ j) (d : Disjoint (s i).home (s j).home) : Disjoint (s i).sites (s j).sites :=
  .union_left (.union_right d (h.home ..)) (.union_right (h.home ..).symm (h.disjoint n))

theorem State.disjoint_ends_home {i j} {a b l l' : Frame} (d : a ⫫ b) (la : l ⫫ a) (lb : l' ⫫ b) : Disjoint (M.ends i a b l 0).home (M.ends j a b l' 1).home :=
  (disjoint_frames.1 d).mono (State.sites_eq (State.piece_apart la).symm).1.le (State.sites_eq (State.piece_apart lb).symm).1.le

omit [RamanujanBound.IsHard (lin R)] [AlgClosed R] in
theorem two {i} {a b l : Frame} (ab : a ⫫ b) (la : l ⫫ a) (lb : l ⫫ b) : Compatible (M.ends i a b l) := (M.compatible_ends (i := fun _ : Unit => i) (l := fun _ => l) (fun _ _ _ => rfl)
  (pairwise_two ab) Subsingleton.pairwise (by simp [la, lb]) (p := 0) (q := 1) (by simp)).comp (Prod.mk_right_injective ())

namespace RationalSpanningFamily
variable (T M) {i : ℕ} {a b l : Frame} {B : Frame →[Sym] F'}

abbrev U (i k a b l) := down γ'.emb.toOpHom (T.V k (M.ends i a b l 0) (M.ends i a b l 1))

theorem along_U (i k) (ab : a ⫫ b) (la : l ⫫ a) (lb : l ⫫ b) : along γ'.emb.toOpHom.toRingHom (T.U M i k a b l) = T.V k (M.ends i a b l 0) (M.ends i a b l 1) :=
  (T.isRat (two ab la lb) (fun _ => M.isRat ..) k).along_down

theorem smul_U (g : Sym) (i k) (ab : a ⫫ b) (la : l ⫫ a) (lb : l ⫫ b) : g • T.U M i k a b l = T.U M i k (g • a) (g • b) (g • l) := by
  have e := M.smul_trial (g := g) (i := i) T.ends (T.lies k) la lb
  rw [← V, ← V, ← T.along_U M i k ab la lb, ← T.along_U M i k (ab.smul g) (la.smul g) (lb.smul g), copy_along] at e
  exact (le_of_along _ e.le).antisymm (le_of_along _ e.ge)

theorem keeps_head [Fintype κ] {c : κ → ℝ} {s t} {D : Trials F' c s t} {spin : ℕ × κ → ℕ} (inj : spin.Injective) (eq : D.V = fun x => T.U M (spin x) x.2)
    (keeps : ∀ X a b l, a ⫫ b → D.Beside X (piece 0 a) b l → B a ∈ keeping X) (i) (la : l ⫫ a) : γ'.emb (B a) ∈ keeping (M.slot i (M.put (piece 0 a) l)).head := by
  obtain ⟨b, ba⟩ := exists_frame a
  obtain ⟨m, d⟩ := exists_frame (a, b)
  obtain ⟨ma, mb⟩ := apart_prod.1 d
  have ab := State.piece_apart (k := 0) ba.symm
  have ma' := (State.piece_apart (k := 0) ma.symm).symm
  suffices γ'.emb (B a) ∈ keeping (M.ends i (piece 0 a) b m 0).head by
    obtain ⟨g, fix, rfl⟩ := Frame.exists_perm₁ (State.piece_apart (k := 0) ma) la
    rw [M.head_congr (h := g * M.put (piece 0 a) (piece 0 m)) (by
      simp only [mul_smul, M.placement_smul_eq (State.piece_apart la.symm), M.placement_smul_eq (State.piece_apart ma').symm, and_true]; exact congrArg (piece 0) fix.symm), ← M.smul_head]
    exact fun x m => mem_copy.2 (by
      rw [smul_mul', show g⁻¹ • γ'.emb (B a) = γ'.emb (B a) by simpa using congr(γ'.emb (B $(inv_smul_eq_iff.2 fix.symm)))]; exact this _ (mem_copy.1 m))
  have lies r : Lies (.range (![piece 0 a, b] r) ∪ .range (piece r m)) (M.ends i (piece 0 a) b m r).head :=
    have e := State.sites_eq (M := M) (i := i) (show ![piece 0 a, b] r ⫫ piece r m by fin_cases r <;> exact (State.piece_apart ‹_›).symm)
    (Slot.lies_head _).mono (Set.union_subset_union e.1.le ((Set.image_mono zone_subset).trans e.2.le))
  have e := (IsRat.iInf fun r : Fin 2 => M.isRat i (M.put (![piece 0 a, b] r) (piece r m))).along_down
  have := keeps_along γ'.emb.toOpHom.toRingHom (keeps (down γ'.emb.toOpHom (⨅ r, (M.ends i (piece 0 a) b m r).head)) a b m ba.symm ⟨inferInstance, fun y d => ?_, fun {c' l} f mc off => ?_⟩)
  · rw [e, iInf_two] at this
    refine keeps_of_inf this ((lies 1).apart (T := .range a ∪ .range (piece 0 m)) (lies_prod.2 ⟨(lies 0).mono (Set.union_subset_union_left _ (Set.range_comp_subset_range _ a)),
      (γ'.emb.lies_iff.2 (a.lies.of fun _ e => by rw [← map_smul, e])).mono Set.subset_union_left⟩) ?_) fun z => ?_
    · simp only [Set.disjoint_union_left, Set.disjoint_union_right]
      exact ⟨⟨disjoint_frames.1 ba, disjoint_frames.1 (State.piece_apart ma)⟩, disjoint_frames.1 (State.piece_apart mb).symm, by rw [← zone_one, ← zone_one]; exact zone_disjoint⟩
    · rw [State.ends, ← div_mul_cancel (M.put ..) (M.put b (piece 1 m)), ← M.smul_head]; exact (congrArg _ z).trans copy_bot
  · refine keeps_apart (d.of fun g fix => ?_)
    simp only [Prod.smul_mk, Prod.mk.injEq] at fix
    have : g • ⨅ r, (M.ends i (piece 0 a) b m r).head = ⨅ r, (M.ends i (piece 0 a) b m r).head := copy_iInf.trans (iInf_congr fun r =>
      (smul_congr (h := 1) (lies r) ⟨by fin_cases r <;> simp [fix], congrArg (piece r) fix.2.2⟩).trans (one_smul ..))
    rw [← e, copy_along] at this
    exact (le_of_along _ this.le).antisymm (le_of_along _ this.ge)
  obtain ⟨j, big⟩ := (Filter.eventually_all.2 fun k => (inj.comp (Prod.mk_left_injective k)).nat_tendsto_atTop.eventually_ne_atTop i).exists_forall_of_atTop
  have sh : Function.Injective fun x : ℕ × κ => (x.1 + j, x.2) := (add_left_injective j).prodMap Function.injective_id
  have c := M.compatible_ends (i := fun x : Option (ℕ × κ) => x.elim i fun x => spin (x.1 + j, x.2)) (l := (·.elim m fun x => l (x.1 + j, x.2))) (p := 0) (q := (·.elim 1 fun _ => 2))
    (Option.injective_iff.2 ⟨inj.comp sh, fun ⟨x, e⟩ => big _ le_add_self _ e⟩) f.1
    (by rintro (_ | x) (_ | y) n; exacts [absurd rfl n, (off _).symm, off _, f.2 (sh.ne (by simpa using n))])
    (Option.rec (by simp [Fin.forall_fin_succ, ma', mb, mc]) fun _ => f.3 _) (by simp [Option.forall])
  have each x := c.comp (Prod.mk_right_injective x)
  refine ⟨j, (distributive_trials ?_ c fun _ _ => M.good ..).down (_fin := Option.rec (by dsimp; infer_instance) fun _ => D.finite ..) γ'.emb.toOpHom fun _ => rfl⟩
  rintro (_ | x)
  · rw [Option.elim_none (down ..), e]; exact (each none).isTest (by simp)
  · rw [Option.elim_some (down ..), eq, T.along_U M _ _ (a := piece 0 a) (b := c') (f.1 (i := 0) (j := 2) (by simp)) (f.3 _ 0) (f.3 _ 2)]; exact T.isTest (each x) _
end RationalSpanningFamily

namespace Imitation
variable (h : Imitation P w T M)
include h

theorem product {s : Fin 2 → Slot A E} (c : Compatible s) {X : Fin 2 → Submodule 𝕍 𝕍} [∀ k, Module.Finite 𝕍 (X k)] {H : Fin 2 → Set GaussianFoundations.Site} (d : Disjoint (H 0) (H 1))
    (home : ∀ k, (s k).home ⊆ H k ∧ Disjoint (H k) (frames s) ∧ Lies (H k) (X k)) {x : Fin 2 → Λ Z γ'} (cl : ∀ k, HasClass γ' Z (K.a + K.centre) dual ((s k).data (X k)) (x k)) (k) :
    rdim 𝕍 ↥(X 0 ⊓ X 1 ⊓ T.V k (s 0) (s 1)) = Λ.dot (Λ.box (x 0) (x 1)) (T.t k) := by
  have l k := (s k).lies_data ((home k).2.2.mono Set.subset_union_left) (Set.union_subset_union (home k).1 (Set.image_mono zone_subset))
  have o i := Set.disjoint_iUnion_right.1 (home i).2.1
  exact mul_left_cancel₀ (a := (T.w.C : ℝ) ^ 2) (by simp [T.w.pos.ne']) ((c.dim₂ T.ends T.deg (fun i => (home i).2.2.mono (home i).2.1.subset_compl_right)
    ((h.box ((l 0).apart (l 1) (.union_left (.union_right d (o ..)) (.union_right (o ..).symm (c.disjoint zero_ne_one))))
      (cl 0) (cl 1)).mono le_self_add) (T.meets k) (liesOn_smul (T.lies k) _ (zone_le 0))).trans (map_smul ..))

theorem exists_classes {B : Frame →[Sym] F'} (idem : ∀ a, B a * B a = B a) {i} (keeps : ∀ {a l : Frame}, l ⫫ a → γ'.emb (B a) ∈ keeping (M.slot i (M.put (piece 0 a) l)).head)
    {a : Fin 2 → Frame} {l : Frame} (ab : a 0 ⫫ a 1) (off : ∀ r, l ⫫ a r) : ∃ x ∈ γ'.rational Z, ∃ y, ∀ k, letI U := T.U M i k (piece 0 (a 0)) (piece 0 (a 1)) l
      B (a 0) * B (a 1) ∈ keeping U ∧ rdim F' (img U (B (a 0) * B (a 1))) = Λ.dot (Λ.box x y) (T.t k) := by
  have ab' := State.piece_apart (k := 0) (State.piece_apart (k := 0) ab.symm).symm
  have off' r := (State.piece_apart (k := 0) (off r).symm).symm
  let s (r : Fin 2) := M.slot i (M.put (piece 0 (a r)) (piece r l))
  have c : Compatible s := by convert Descent.two (M := M) (i := i) ab' (off' 0) (off' 1); ext r; fin_cases r <;> rfl
  have sites (r : Fin 2) := State.sites_eq (M := M) (i := i) (State.piece_apart (k := r) (off' r)).symm
  have lies r : Lies (.range (a r)) (γ'.emb (B (a r))) := γ'.emb.lies_iff.2 ((a r).lies.of fun _ e => by rw [← map_smul, e])
  have d r k : Disjoint (.range (a r)) ((s k).g '' .range A.frame) := (disjoint_frames.1 (State.piece_apart (off r)).symm).mono_right (sites k).2.le
  have p r := projects_span (e := γ'.emb (B (a r))) (by rw [← map_mul, idem])
  replace keeps (r : Fin 2) := keeps (State.piece_apart (k := r) (off r))
  choose x cl using fun r => (c.comp (f := fun _ : Unit => r) fun _ _ _ => rfl).exists_class Z (M.good ..) (p r) ((lies r).mono (d r r).subset_compl_right) (by rw [top_inf_eq]; exact keeps r)
    (Slot.isRat_data _ T.extend (.inf (.inf .top ⟨F' ∙ B (a r), inferInstance, along_span⟩) (M.isRat ..)))
  simp only [top_inf_eq] at cl
  refine ⟨_, (cl 0).mem, x 1, fun k => ?_⟩
  have kp r : γ'.emb (B (a r)) ∈ keeping (T.V k (s 0) (s 1)) := by
    have f {X : Submodule 𝕍 𝕍} [Module.Finite 𝕍 X] (l : Lies (frames s) X) := keeps_apart (l.apart (lies r) (Set.disjoint_iUnion_right.2 (d r)).symm)
    have sub k {z} := (zone_le (s := s) (z := z) k subset_rfl).trans zones_subset
    have m k c := (((s k).port T.ends K.centre_mem).lies.2 c).mono (sub k)
    have g k : γ'.emb (B (a r)) ∈ keeping ((s k).success T.w) := fun x m => ⟨(show _ ∈ keeping (s k).head by
      obtain rfl | n := eq_or_ne r k; · exact keeps r
      exact keeps_apart ((s k).lies_head.apart (lies r) (.union_left ((disjoint_frames.1 (State.piece_apart (by
        fin_cases r <;> fin_cases k; exacts [absurd rfl n, ab.symm, ab, absurd rfl n]))).mono_left (sites k).1.le) ((d r k).symm.mono_left (Set.image_mono zone_subset)))))
      x ⟨m.1, ((s k).tail_le T.ends m.2).1⟩ |>.1, f (((s k).lies_tail T.ends _).mono (sub k)) x m.2⟩
    exact keeping_inf (f (lies_meet ((T.regular k).1.image _) (fun _ => lies_sup (m 0 _) (m 1 _)) (liesOn_smul (T.lies k) _ (sub 0)))) (keeping_inf (g 0) (g 1))
  have e : along γ'.emb.toOpHom.toRingHom (T.U M i k (piece 0 (a 0)) (piece 0 (a 1)) l) = T.V k (s 0) (s 1) := T.along_U M i k ab' (off' 0) (off' 1)
  have im := along_img.trans ((congrArg₂ img e (map_mul γ'.emb ..)).trans (((p 0).inf (p 1) (commute_lies (lies 0) (lies 1) (disjoint_frames.1 ab))).img_eq (mul_mem (kp 0) (kp 1))))
  refine ⟨mem_keeping.2 (le_of_along γ'.emb.toOpHom (im.trans_le (inf_le_left.trans e.ge))), ?_⟩
  rw [← rdim_along_eq γ'.emb.toOpHom.toRingHom, im, inf_comm]
  exact h.product c (X := fun r => 𝕍 ∙ γ'.emb (B (a r))) (H := (.range <| a ·)) (disjoint_frames.1 ab)
    (fun r => ⟨(sites r).1.subset.trans (Set.range_comp_subset_range _ (a r)), Set.disjoint_iUnion_right.2 (d r), lies_span (lies r)⟩) cl k

variable [RamanujanBound.IsHard (lin F')] [γ'.HasSections] [Fintype κ]

theorem cycle {c : κ → ℝ} {s t : ℝ} (e : ∑ k, c k • T.t k = s • G) (trace : ∀ n, tr ((loop P * loop G) ^ (n + 1)) = t) {spin : ℕ × κ → ℕ} (inj : spin.Injective)
    {n} {a : Fin (n + 2) → Frame} {l} {j : Fin (n + 2) → ℕ} (f : Fresh a l) (i : j.Injective) :
    ∑ k : Fin (n + 2) → κ, (∏ i, c (k i)) * rdim F' ↥(⨅ i, T.U M (spin (j i, k i)) (k i) (a i) (a (i + 1)) (l (j i, k i))) = s ^ (n + 2) * t := by
  have ne (e : Fin (n + 2)) : e ≠ e + 1 := by simp
  trans tr (MultilinearMap.mkPiAlgebraFin ℝ (n + 2) _ fun _ => ∑ k, c k • (loop P * loop (T.t k)))
  swap
  · simp only [← mul_smul_comm, ← Finset.mul_sum, ← map_smul, ← map_sum, e]; simp only [map_smul, mul_smul_comm, MultilinearMap.mkPiAlgebraFin_apply_const, smul_pow, trace]; rfl
  rw [MultilinearMap.map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  replace i : (fun e => (j e, k e)).Injective := .of_comp (f := Prod.fst) i
  have o x r e := (State.piece_apart (k := r) (f.3 x e)).symm
  have sees {e e'} (n : e ≠ e') r r' z := h.two ((inj.comp i).ne n) (o _ r z) (o _ r' z) (State.piece_apart (State.piece_apart (f.2 (i.ne n.symm))).symm)
  rw [MultilinearMap.map_smul_univ, map_smul, ← rdim_along_eq γ'.emb.toOpHom.toRingHom, along_iInf, iInf_congr fun e => T.along_U M _ _ (f.1 (ne e)) (f.3 ..) (f.3 ..)]
  exact congrArg _ (T.cycle (M.compatible_ends (inj.comp i) f.1 (f.2.comp_of_injective i) (fun _ => f.3 _) ne) (H := (.range <| a ·))
    (fun e r => by fin_cases r <;> exact (State.sites_eq (o ..)).1) (fun _ _ n => disjoint_frames.1 (f.1 n)) (fun _ _ => M.good ..) (fun _ _ => M.isRat ..) h.symm h.mem
    (fun e => ⟨sees (ne e) .., sees (ne e).symm ..⟩) k)

variable (nd : ∀ x ∈ γ'.rational Z, (∀ y ∈ γ'.rational Z, Λ.dot x y = 0) → x = 0) (one : p ∈ γ'.rational Z ∧ ∀ y ∈ γ'.rational Z, Λ.dot p y = Λ.dot w y)
  {d : κ → ℝ} (pos : ∀ k, 0 < d k) (sum : ∑ k, d k ≤ 1) (null : ∑ k, d k • T.t k ∈ products Z γ')
include nd one pos sum null

set_option maxHeartbeats 800000 in
theorem steady (m : G ∈ γ'.rational _) (sy : Λ.transpose G = G) : ∃ s > (0 : ℝ), ∃ c : κ → ℝ, ∑ k, c k • T.t k = s • G ∧ ∀ {spin : ℕ × κ → ℕ} {a b l}, spin.Injective → Fresh ![a, b] l →
    Steady (fun x => T.U M (spin x) x.2 a b (l x)) c d (Λ.dot (Λ.box p p) (∑ k, d k • T.t k)) (s ^ 2 * tr ((loop P * loop G) ^ 2)) := by
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (T.span.ge m)
  obtain ⟨s, s0, small⟩ := (Filter.eventually_all.2 fun k => ((continuous_mul_const (c k)).abs.tendsto' 0 0 (by simp)).eventually_le_const (pos k)).exists_gt
  replace e : ∑ k, (s * c k) • T.t k = s • G := by simp only [← e, Finset.smul_sum, mul_smul]
  refine ⟨s, s0, _, e, fun {spin a b l} inj f => ?_⟩
  have ab : a ⫫ b := f.1 zero_ne_one
  have eq (x : ℕ × κ) := T.along_U M (spin x) x.2 ab (f.3 x 0) (f.3 x 1)
  have pair (c : κ → ℝ) {i j} (n : i ≠ j) : ∑ k, ∑ k', c k * c k' * rdim F' ↥(T.U M (spin (i, k)) k a b (l (i, k)) ⊓ T.U M (spin (j, k')) k' a b (l (j, k'))) =
      Λ.dot (Λ.comp P (Λ.comp (∑ k, c k • T.t k) P)) (∑ k, c k • T.t k) := by
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun k _ => ?_)
    have ne : (j, k') ≠ (i, k) := by simp [n.symm]
    have c := (M.compatible_ends inj f.1 f.2 f.3 (p := 0) (q := 1) (by simp)).comp (f := ![((j, k'), 0), ((i, k), 0), ((j, k'), 1), ((i, k), 1)])
      (by simp [Function.Injective, Fin.forall_fin_succ, n, n.symm])
    have sees r := h.two (inj.ne ne) (State.piece_apart (k := r.1) (f.3 _ r)).symm (State.piece_apart (k := r.1) (f.3 _ r)).symm (State.piece_apart (State.piece_apart (f.2 ne.symm)).symm)
    have homes x y := M.disjoint_ends_home (i := spin x) (j := spin y) ab (f.3 x 0) (f.3 y 1)
    rw [← rdim_along_eq γ'.emb.toOpHom.toRingHom, along_inf, eq (i, k), eq (j, k'), mul_assoc, mul_left_comm, ← T.dim₄ c lies_top (sees 0) (sees 1) h.symm h.mem lies_top
      ⟨((c.disjoint_sites (i := 0) (j := 2) (by simp) (homes ..)).union_right (c.disjoint_sites (i := 0) (j := 3) (by simp) (homes ..))).subset_compl_right,
        ((c.disjoint_sites (i := 1) (j := 2) (by simp) (homes ..)).union_right (c.disjoint_sites (i := 1) (j := 3) (by simp) (homes ..))).subset_compl_right,
        Set.subset_union_left, Set.subset_union_right⟩, top_inf_eq]; rfl
  refine ⟨small, sum, fun j => ?_, fun i j n => (pair d n).trans ?_, fun i j n => (pair _ n).trans ?_⟩
  · simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
    have c := Descent.two (M := M) (i := spin (j, k)) ab (f.3 (j, k) 0) (f.3 _ 1)
    rw [← rdim_along_eq γ'.emb.toOpHom.toRingHom, eq (j, k), ← h.product (X := fun _ => ⊤) (x := fun _ => p) (H := (M.ends (spin (j, k)) a b (l (j, k)) · |>.home)) c (M.disjoint_ends_home ab (f.3 _ 0) (f.3 _ 1))
      (fun r => ⟨subset_rfl, Set.disjoint_iUnion_right.2 (c.home r), lies_top⟩) fun r => ?_, top_inf_eq, top_inf_eq]
    obtain ⟨x, c, e⟩ := h.one (spin (j, k)) (M.put (![a, b] r) (piece r (l (j, k))))
    exact sub_eq_zero.1 (nd _ (sub_mem c.mem one.1) fun y m => by simp [e y m, one.2 y m]) ▸ c
  · suffices ∀ x ∈ products Z γ', ∀ y ∈ products Z γ', Λ.dot (Λ.comp P (Λ.comp x P)) y = Λ.dot (Λ.box p p) x * Λ.dot (Λ.box p p) y by rw [sq]; exact this _ null _ null
    have app {x y} (a : x ∈ γ'.rational Z) (b : y ∈ γ'.rational Z) : Λ.dot (Λ.app P x) y = Λ.dot p x * Λ.dot p y := by
      rw [← Λ.dot_box, h.square _ (Germs.box_mem a b), Λ.box_dot_box, one.2 x a, one.2 y b]
    intro x a y b
    induction a, b using Submodule.span_induction₂ with
    | mem_mem _ _ a b =>
      obtain ⟨x, mx, y, my, rfl⟩ := a; obtain ⟨x', mx', y', my', rfl⟩ := b
      rw [Λ.dot_box, Λ.app_comp, Λ.app_comp]; simp [Λ.dot_comm x, app mx' mx, app my my']; ring
    | _ => simp only [map_zero, map_add, map_smul, FunLike.coe_zero, FunLike.coe_add, FunLike.coe_smul, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; grind only
  · rw [e, Λ.dot_comm, dot_eq_tr, tr_comm]; simp [loop_comp, sy, sq, mul_assoc]

set_option maxHeartbeats 600000 in
theorem isotropic [Saturated F'] [AlgClosed F'] : Λ.dot (w - p) (w - p) = 0 := by_contra fun ne => by
  obtain ⟨σ, inj⟩ := Countable.exists_injective_nat (ℕ × κ)
  have even : (2 * σ ·).Injective := (mul_right_injective₀ two_ne_zero).comp inj
  have dis {σ : ℕ × κ → ℕ} (inj : σ.Injective) {n} {a : Fin n → Frame} {l} (p q : ℕ → Fin n) (f : Fresh a l) (ne : ∀ j, p j ≠ q j) :
      Distributive fun x => T.U M (σ x) x.2 (a (p x.1)) (a (q x.1)) (l x) := by
    have c := M.compatible_ends inj f.1 f.2 f.3 (p := (p ·.1)) (q := (q ·.1)) (ne ·.1)
    have := distributive_trials (fun x => T.isTest (s := M.ends (σ x) (a (p x.1)) (a (q x.1)) (l x)) (c.comp (Prod.mk_right_injective x)) x.2) c fun _ _ => M.good ..
    exact this.down γ'.emb.toOpHom fun x => T.along_U M (σ x) x.2 (f.1 (ne x.1)) (f.3 x _) (f.3 x _)
  obtain ⟨G, mG, sG, kills, t, t0, trace⟩ := exists_projector nd h.mem h.symm one h.square ne fun G m sy => by
    obtain ⟨s, s0, c, -, st⟩ := h.steady nd one pos sum null m sy
    obtain ⟨l, f, -⟩ := exists_fresh κ (pairwise_two (Frame.fst_apart_snd (a := default))) (default : Frame)
    obtain ⟨_, _, _, _, sp, -⟩ := (dis inj 0 1 f (by simp)).exists_splits inferInstance (mul_one 1) fun _ => one_mem _
    exact nonneg_of_mul_nonneg_right ((st inj f).nonneg sp) (by positivity)
  obtain ⟨s, s0, c, e, st⟩ := h.steady nd one pos sum null mG sG
  rw [trace 1] at st
  let D : Trials F' c s t := ⟨fun x => T.U M (2 * σ x) x.2, inferInstance, fun g x a b l v ab la lb => by rw [← T.smul_U M g _ _ ab la lb, mem_copy, inv_smul_smul],
    dis even, ⟨d, _, st even⟩, h.cycle e trace even⟩
  obtain ⟨B, idem, ne, mem⟩ := exists_event D.overlap s0 t0
  obtain ⟨a, b, ab⟩ : ∃ a b : Frame, a ⫫ b := ⟨_, _, Frame.fst_apart_snd (a := default)⟩
  have ab' := State.piece_apart (k := 0) (State.piece_apart (k := 0) ab.symm).symm
  have zero := D.moment_eq_zero ab' (T.U M · · (piece 0 a) (piece 0 b)) inj (fun _ _ => rfl) (fun i f => ⟨by have := dis i 0 1 f (by simp); exact this, st i f⟩)
    (IsIdempotentElem.mul_of_commute ((ab.hom B).symm.hom B).symm.commute (idem a) (idem b)) (a, b)
  refine ne a b ab (zero fun i => ?_)
  obtain ⟨l, off⟩ := exists_frame (a, b)
  obtain ⟨x, mx, y, e⟩ := h.exists_classes idem (T.keeps_head M (D := D) even rfl (fun X a b l ab h => mem _ _ _ (have := h.finite; isClosed_keeping _) h.keeps fun c k => by
    replace ab := State.piece_apart (k := 0) ab
    simp only [apart_prod] at k
    exact D.keeps_beside (a := piece 0 a) h (by simp [Pairwise, Fin.forall_fin_succ, ab, ab.symm, k, k.1.symm, k.2.1.symm]) k.2.2.symm) i) (a := ![a, b]) (l := l) ab (by simpa using apart_prod.1 off)
  refine ⟨fun k => Λ.dot (Λ.box x y) (T.t k), by simpa only [map_sum, map_smul, kills x mx, smul_eq_mul, mul_zero] using congrArg (Λ.dot (Λ.box x y)) ‹∑ k, c k • T.t k = s • G›, fun k l' off' => ?_⟩
  obtain ⟨g, fix, rfl⟩ := Frame.exists_perm₁ off off'
  obtain ⟨(p : g • a = a), (q : g • b = b)⟩ := Prod.ext_iff.1 fix
  have f {a : Frame} (d : l ⫫ a) := (State.piece_apart (k := 0) d.symm).symm
  have x := T.smul_U M g i k ab' (f (a := a) (apart_prod.1 off).1) (f (a := b) (apart_prod.1 off).2)
  rw [show g • piece 0 a = piece 0 a from congrArg (piece 0) p, show g • piece 0 b = piece 0 b from congrArg (piece 0) q] at x
  have y : g • (B a * B b) = B a * B b := by rw [smul_mul', ← map_smul B, ← map_smul B, p, q]
  rw [← x, ← y, ← copy_img]
  replace e := e k
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
  exact ⟨keeps_along (MulSemiringAction.toRingHom _ F' g) e.1, (rdim_along_eq (MulSemiringAction.toRingHom _ F' g) (img (T.U M i k (piece 0 a) (piece 0 b) l) (B a * B b))).trans e.2⟩
end Imitation
end GaussianVarieties.Descent
