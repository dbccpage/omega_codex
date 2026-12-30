import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.GenericShtuka
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Main

noncomputable section
namespace FormsAsCovers.Summit.Square
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls Grand Grand.Far Grand.Count Filter Topology FormsAsCovers.Powers Shtuka Shtuka.Base

variable {L : Lin} [World L] [Arith L] {B C : Base} {ι : Type} [Finite ι]

def times (B C : Base) : Base where
  𝒰 := (uiter (exists_sections B.𝒰 B.ξ).choose fun _ => C.𝒰).map fun p => (p.1 (C.ξ p.2)).pair p.2
  ξ m := C.ξ m.unpair.2
  tendsto U u := eventually_uiter.2 (.of_forall fun _ => by simpa using C.tendsto.eventually_mem u)

theorem eventually_times (P : ℕ → ℕ → Prop) :
    (∀ᶠ m : ℕ in (times B C).𝒰, P m.unpair.1 m.unpair.2) ↔ ∀ᶠ ω : ℝ → ℕ in (exists_sections B.𝒰 B.ξ).choose, ∀ᶠ i in C.𝒰, P (ω (C.ξ i)) i := by simp [times]

variable (B C) in
def snd : (times B C).Hom C := ⟨(·.unpair.2), fun S m => (eventually_times fun _ i => i ∈ S).2 (.of_forall fun _ => m), .of_forall fun _ => rfl⟩

variable (h : C.Hom B)

def fst : (times B C).Hom B :=
  have sec S (m : S ∈ B.𝒰) := (eventually_times (B := B) (C := C) fun j i => j ∈ S ∧ B.ξ j = C.ξ i).2 <|
    ((exists_sections B.𝒰 B.ξ).choose_spec S m).mono fun _ m => ((h.tendsto.eventually m).and h.same).mono fun _ e => e.2 ▸ e.1
  ⟨(·.unpair.1), fun S m => (sec S m).mono fun _ => And.left, (sec _ univ_mem).mono fun _ => And.right⟩

def toSquare : (times B C).Hom (times B B) where
  toFun m := m.unpair.1.pair (h.toFun m.unpair.2)
  tendsto := tendsto_iff_forall_eventually_mem.2 fun S m => by
    rw [eventually_times fun j i => j.pair (h.toFun i) ∈ S]
    filter_upwards [(eventually_times (B := B) (C := B) fun j i => j.pair i ∈ S).1 (by simpa using m)] with ω m
    filter_upwards [h.tendsto.eventually m, h.same] with i m e using by rwa [← e]
  same := ((snd B C).tendsto.eventually h.same).mono fun _ e => by simpa [times, snd] using e

theorem above_times (X x) : above (C.base L) X x ≤ above ((fst h).emb L).range (sysMap ((snd B C).emb L) X) x := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp only [above, sysMap_sys, Sys.hull_sys, Emb.excess_hom_eq]
  have := exc_nonneg N A
  gcongr ?_ / _ / _
  refine @le_ciInf _ _ _ ⟨⟨⊤, Class.top _⟩⟩ _ _ fun K => le_of_forall_gt_imp_ge_of_dense fun c lt => ?_
  obtain ⟨Z, e⟩ := (SitedFieldEmbedding.range_apply _).1 K.2
  obtain ⟨⟨Z, _, rfl⟩, ⟨N, _, rfl⟩, A, _, rfl⟩ := And.intro (exists_ultralimit_eq Z) (And.intro (exists_ultralimit_eq N) (exists_ultralimit_eq A))
  simp only [← e, Hom.emb_ultralimit₂] at lt
  obtain ⟨ω, le⟩ := ((eventually_times fun j i => exc (N i) (Z j) + x.exp * exc (Z j) (A i) ≤ c).1
    (((tendsto_exc_ultralimit (times B C).𝒰 _ _).add ((tendsto_exc_ultralimit _ _ _).const_mul _)).eventually_le_const lt)).exists
  exact (rawHull_le x.exp_nonneg (C.base_iff.2 ⟨(Z <| ω ·), rfl⟩)).trans (le_of_tendsto ((tendsto_exc_ultralimit C.𝒰 _ _).add ((tendsto_exc_ultralimit C.𝒰 _ _).const_mul _)) le)

theorem emb_base (Z : ℝ → (Kbar L).lin.Sub ι) : h.emb L (ulim _ fun i => Z (B.ξ i)) = ulim _ fun i => Z (C.ξ i) :=
  (h.emb_ultralimit₂ _).trans (dist_eq_zero.1 (tendsto_nhds_unique_of_eventuallyEq (tendsto_dist_ultralimit C.𝒰 _ _) tendsto_const_nhds (h.same.mono fun _ e => by simp [e])))

theorem emb_same (k : C.Hom B) {X : (B.Field L).Sub ι} (m : B.base L X) : h.emb L X = k.emb L X := by
  obtain ⟨Z, rfl⟩ := B.base_iff.1 m; rw [emb_base, emb_base]

theorem emb_const (X : (Const L).Sub ι) : h.emb L ((Kbar L).powConst B.𝒰 X) = (Kbar L).powConst C.𝒰 X := by
  simpa only [ulim_const_eq_ultrapowerDiagonal] using! emb_base h fun _ => (Kbar L).const X

theorem emb_mem {X : (B.Field L).Sub ι} : B.consts L X → C.consts L (h.emb L X) := by rintro ⟨X, -, rfl⟩; exact ⟨X, trivial, (emb_const h X).symm⟩

theorem emb_flow (t) (X : (B.Field L).Sub ι) : h.emb L ((B.flow L).emb t X) = (C.flow L).emb t (h.emb L X) := by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; simp [Base.flow]

def pullPart {𝓕 : Factor} (P : B.Part L 𝓕) : C.Part L 𝓕 := ⟨(h.emb L).comp P.emb, (emb_mem h <| P.const ·), fun t X => (congrArg _ (P.flow t X)).trans (emb_flow ..), P.sharp,
  P.legs.imp fun M => .imp_right fun e i => .trans (b := sysMap (h.emb L) (B.legs L i)) (by rw [← e, ← (M i).sys_source]; simp only [sysMap_sys]; rfl) <| by
    simp only [Base.legs, sysMap_sys]
    refine congrArg₂ _ (by simp) ?_
    fin_cases i
    exacts [emb_base h fun t => (Kbar L).flow t _, by simpa only [ulim_const_eq_ultrapowerDiagonal] using! emb_base h fun _ => SubField.inclusion (Kbar L).int_le (mark L)]⟩

variable (L B) in
structure Copies (u : ℕ) where
  C : Base
  hom : Fin (u + 1) → C.Hom B
  fast {X : ℕ → Sys (B.Field L)} {g e : ℝ} : (∀ a, (X a).Over (B.consts L) ⊤) → Fast (B.consts L) X (g + e) → Fast (B.base L) X e →
    letI Y a := ∏ i, sysMap ((hom i).emb L) (X a); Fast (C.consts L) Y (g + (u + 1) * e) ∧ Fast (C.base L) Y ((u + 1) * e)

theorem emb_comp {D : Base} (k : D.Hom C) (X : (B.Field L).Sub ι) : (h.comp k).emb L X = k.emb L (h.emb L X) := by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; simp only [Hom.emb_ultralimit₂]; rfl

variable (L B) in
def copies : ∀ u, Copies L B u
  | 0 => ⟨B, fun _ => .id B, fun _ a b => by simpa using And.intro (a.map (Base.Hom.id B).consts) (b.map (Base.Hom.id B).base)⟩
  | u + 1 => ⟨times B (copies u).C, Fin.cons (fst ((copies u).hom 0)) fun i => ((copies u).hom i).comp (snd ..), fun {X g e} o a b => by
    generalize copies u = K
    have x a := over_emb (k := (times B K.C).consts L) (emb_mem (fst (K.hom 0))) (o a)
    have y a : (∏ i, sysMap (((K.hom i).comp (snd B K.C)).emb L) (X a)).Over ((times B K.C).consts L) ⊤ :=
      Finset.prod_induction _ (Sys.Over · ((times B K.C).consts L) ⊤) (fun _ _ => .mul) .one fun _ _ => over_emb (emb_mem _) (o a)
    have fast : Fast ((fst (K.hom 0)).emb L).range (fun a => ∏ i, sysMap (((K.hom i).comp (snd B K.C)).emb L) (X a)) ((u + 1) * e) := by
      obtain ⟨η, p, c, l⟩ := (K.fast o a b).2
      refine ⟨η, p, c, l.mono fun a l => (l.trans (above_times (K.hom 0) _ _)).trans_eq ?_⟩
      beta_reduce; rw [← (X a).sys_source]; simp only [map_prod, sysMap_sys, emb_comp]
    simp only [Fin.prod_univ_succ (n := u + 1), Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
    refine ⟨(fast_mul (fst _).consts a fast x y).mono (by linarith), (fast_mul (fst _).base b fast (fun a => ?_) fun a => ?_).mono (by linarith)⟩
    · exact over_emb (consts_le _ <| emb_mem _ ·) (o a)
    · exact Finset.prod_induction _ (Sys.Over · ((times B K.C).base L) ⊤) (fun _ _ => .mul) .one fun _ _ => over_emb (consts_le _ <| emb_mem _ ·) (o a)⟩

theorem exists_toSquare : ∀ {u} {i j : Fin (u + 1)}, i < j → ∃ g : (copies L B u).C.Hom (copies L B 1).C, ∀ k, ((copies L B 1).hom k).comp g = (copies L B u).hom (![i, j] k)
  | 0, i, j, l => by omega
  | u + 1, i, j, l => by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt l)
    have ext {B C : Base} {a b : C.Hom B} (e : ∀ m, a.toFun m = b.toFun m) : a = b := by cases a; cases b; congr; exact funext e
    cases i using Fin.cases with
    | zero => exact ⟨toSquare ((copies L B u).hom j), Fin.forall_fin_two.2 ⟨
        ext fun m => (congrArg Prod.fst (Nat.unpair_pair m.unpair.1 (((copies L B u).hom j).toFun m.unpair.2)) :), ext fun _ => congrArg Prod.snd (Nat.unpair_pair ..)⟩⟩
    | succ i =>
      obtain ⟨g, e⟩ := exists_toSquare (Fin.succ_lt_succ_iff.1 l)
      exact ⟨g.comp (snd ..), Fin.forall_fin_two.2 ⟨congrArg (·.comp (snd B _)) (e 0), congrArg (·.comp (snd B _)) (e 1)⟩⟩

attribute [irreducible] copies

variable {n : ℕ} [HasField n] [NeZero n]

theorem Copies.independent {G : Total.Ground L n} {u} (K : Copies L G.B u) (full : G.IsFull) (𝓖 : Setting L n) (rank : 2 ≤ frank n) :
    Base.Independent fun i => (K.hom i).pull G.x := by
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt (a := (1 / 4 : ℝ)) (by norm_num) (u + 1)
  have := mul_nonneg u.cast_nonneg ε0.le
  have two : (2 : ℝ) ≤ frank n := mod_cast rank
  obtain ⟨q, q1, V, v, h⟩ := ((eventually_gt_atTop 1).and (exists_run_ent 𝓖.isSharp (e := 2 * frank n - ε) (by simpa))).exists
  have ⟨e, lq⟩ := And.intro (Real.exp_log (one_pos.trans q1)) (Real.log_pos q1)
  obtain ⟨a, b⟩ := K.fast (g := 2 * q.log) (e := (2 * frank n - 2 - 2 * ε) * q.log) (fun a => over_emb G.x.const ((Sht.scaling _ _).over_run (Sht.IsTame.over v) q a))
    (((fast_of_ent (e' := 2 * frank n - 2 * ε) _ (Sht.IsTame.over v) q1 (by linarith) (by linarith) h).mono (by linarith)).map G.x.consts) <| by
      obtain ⟨A, ne, tame, rfl⟩ := v
      obtain ⟨Y, -, gives⟩ := tame.1
      obtain ⟨_, -, x, η, p, c, l⟩ := exists_fast ne gives G.B (Sht.finiteOnLegs tame) (g := (2 * frank n - ε) * q.log) (e := (2 * frank n - 2 - 2 * ε) * q.log) lq.le
        (mul_nonneg (by linarith) lq.le) (by linarith [mul_pos ε0 lq]) fun a => by rw [e]; linarith [h a]
      exact ⟨η, p, c, l.mono fun _ l => (l.trans (full.le ..)).trans_eq (by rw [e])⟩
  refine ⟨fun _ => V, fun _ => v, q, q1, ?_⟩
  simp only [Hom.emb_pull, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_succ]
  refine ⟨a.mono ?_, b.mono ?_⟩ <;> linarith only [mul_lt_mul_of_pos_right small lq]

end FormsAsCovers.Summit.Square
