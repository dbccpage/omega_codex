import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Ranks

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets

variable {Ω : Lin} [Tensor Ω] {R : Set Site} {a b p q : JetPiece Ω} {X Z A N r s : Ω.Sub Unit}

namespace Rotations

theorem exc_sup_inf_eq_of_indep (x : X ≤ N) (z : Z ≤ N) (i : Indep r N) (j : Indep A N) : exc X (Z ⊔ (r ⊔ A ⊓ N)) = exc X (Z ⊔ (r ⊔ A)) := by
  refine le_antisymm ?_ (by grw [inf_le_left (a := A)])
  grw [← Jets.excess_inf_of_le₈ (B := Z ⊔ (r ⊔ A)) x, sup_inf_assoc_of_le _ z, i.sup_inf j, inf_le_left (a := r)]

variable (Ω) in
structure Pads where
  (Q U U' : Set Site)
  (N K N' K' : Ω.Sub Unit)
  on : On U N ∧ On U K
  on' : On U' N' ∧ On U' K'
  le : K ≤ N
  le' : K' ≤ N'
  disjoint : Disjoint U (U' ∪ Q)
  disjoint' : Disjoint U' (U ∪ Q)

namespace Pads
variable (w : Pads Ω)

structure Carry (a : JetPiece Ω) : Prop where
  on_src : On (w.U' ∪ w.Q) a.src
  on_rel : On (w.U' ∪ w.Q) a.rel
  on_ker : On (w.U ∪ w.Q) a.ker
  src : a.src ≤ w.N'
  rel : w.K' ≤ a.rel ∧ a.rel ≤ w.N'
  ker : w.K ≤ a.ker ∧ a.ker ≤ w.N

@[simps] def mark (q : JetPiece Ω) : JetPiece Ω := ⟨q.src ⊓ w.N', w.K' ⊔ q.rel ⊓ w.N', w.K ⊔ q.ker ⊓ w.N⟩

def size (s r : Ω.Sub Unit) (a : JetPiece Ω) : ℝ := exc (s ⊓ (a.src ⊓ w.N)) (r ⊔ (a.ker ⊔ a.rel ⊓ w.N))

def gap (a b : JetPiece Ω) : ℝ := (dist (w.K' ⊔ a.src) (w.K' ⊔ b.src) + dist a.rel b.rel) * exc w.N w.K + dist a.ker b.ker * exc w.N' w.K'

theorem carry_mark (o : q.In (On w.Q)) : w.Carry (w.mark q) where
  on_src := Class.inf _ (On.inr o.src) (On.inl w.on'.1)
  on_rel := Class.sup _ (On.inl w.on'.2) (Class.inf _ (On.inr o.rel) (On.inl w.on'.1))
  on_ker := Class.sup _ (On.inl w.on.2) (Class.inf _ (On.inr o.ker) (On.inl w.on.1))
  src := inf_le_right
  rel := ⟨le_sup_left, sup_le w.le' inf_le_right⟩
  ker := ⟨le_sup_left, sup_le w.le inf_le_right⟩

theorem size_le (h : w.Carry a) (k : w.Carry b) (os : On (w.U ∪ w.U' ∪ w.Q)ᶜ s) (or : On w.U'ᶜ r) : w.size s r a ≤ w.size s r b + w.gap a b := by
  have cut {X Z} (x : X ≤ w.N) : exc X (a.ker ⊔ Z ⊓ w.N) = exc X (a.ker ⊔ Z) := by rw [← sup_inf_assoc_of_le _ h.ker.2, Jets.excess_inf_of_le₈ x]
  have mul {X Z : Ω.Sub Unit} (x : On (w.U' ∪ w.Q) X) (z : On (w.U' ∪ w.Q) Z) : exc (X ⊓ w.N) (a.ker ⊔ Z ⊓ w.N) ≤ exc X Z * exc w.N w.K := by
    grw [cut inf_le_right, ← h.ker.1, sup_comm, Maass.excess_inf_sup_of_on_compl₂ x z (On.compl w.on.1 w.disjoint.symm) (On.compl w.on.2 w.disjoint.symm)]
  have n := exc_nonneg w.N w.K
  have n' := exc_nonneg w.N' w.K'
  have h₁ : exc (s ⊓ (a.src ⊓ w.N)) (s ⊓ (b.src ⊓ w.N) ⊔ (r ⊔ (a.ker ⊔ a.rel ⊓ w.N))) ≤ dist (w.K' ⊔ a.src) (w.K' ⊔ b.src) * exc w.N w.K := by
    have i {X : Ω.Sub Unit} (x : On (w.U ∪ w.U' ∪ w.Q) X) : Indep s X := (On.indep_compl x os).symm
    have j {X : Ω.Sub Unit} (x : On (w.U' ∪ w.Q) X) : On (w.U ∪ w.U' ∪ w.Q) (X ⊓ w.N) := Set.union_assoc .. ▸ Class.inf _ (On.inr x) (On.inl w.on.1)
    grw [← excess_le_dist₂, ← excess_mono₃ (le_sup_right (b := a.src)) (sup_le_sup_right h.rel.1 b.src), ← mul h.on_src (Class.sup _ h.on_rel k.on_src),
      ← excess_inf_right_le (a.src ⊓ w.N) _ s]
    have t {X : Ω.Sub Unit} (x : On (w.U' ∪ w.Q) X) : Indep X w.N := On.indep_compl x (On.compl w.on.1 w.disjoint.symm)
    rw [(t h.on_rel).sup_inf (t k.on_src), ← sup_assoc a.ker, inf_comm _ s, inf_comm _ s,
      (i (Class.sup _ (On.mono h.on_ker (by gcongr; simp)) (j h.on_rel))).inf_sup (i (j k.on_src))]
    exact excess_mono₃ le_rfl (sup_le (le_sup_of_le_right (le_sup_of_le_right inf_le_right)) le_sup_left)
  have h₂ : exc ((r ⊔ (b.ker ⊔ b.rel ⊓ w.N)) ⊓ w.N') (r ⊔ (a.ker ⊔ a.rel ⊓ w.N)) ≤ dist a.rel b.rel * exc w.N w.K + dist a.ker b.ker * exc w.N' w.K' := by
    have x := On.compl w.on'.1 w.disjoint'.symm
    have y : exc (b.ker ⊓ w.N') (a.ker ⊔ a.rel ⊓ w.N) ≤ exc b.ker a.ker * exc w.N' w.K' := by
      grw [cut (inf_le_of_left_le k.ker.2), ← h.rel.1, Maass.excess_inf_sup_of_on_compl₂ k.on_ker h.on_ker x (On.compl w.on'.2 w.disjoint'.symm)]
    rw [← sup_assoc r b.ker, sup_comm _ (b.rel ⊓ _), sup_inf_assoc_of_le _ (inf_le_of_left_le k.rel.2),
      (On.indep_compl w.on'.1 or).symm.sup_inf (On.indep_compl k.on_ker x), sup_left_comm, dist_comm a.rel, dist_comm a.ker]
    grw [excess_sup_sup, excess_eq_zero₂.2 inf_le_left, zero_add, excess_sup_le₂, y, mul k.on_rel h.on_rel, excess_le_dist₂ b.rel, excess_le_dist₂ b.ker]
  have t := excess_triangle₄ (s ⊓ (b.src ⊓ w.N)) ((r ⊔ (b.ker ⊔ b.rel ⊓ w.N)) ⊓ w.N') (r ⊔ (a.ker ⊔ a.rel ⊓ w.N))
  have u := excess_triangle₄ (s ⊓ (a.src ⊓ w.N)) (s ⊓ (b.src ⊓ w.N) ⊔ (r ⊔ (a.ker ⊔ a.rel ⊓ w.N))) (r ⊔ (a.ker ⊔ a.rel ⊓ w.N))
  rw [Jets.excess_inf_of_le₈ (inf_le_of_right_le (inf_le_of_left_le k.src))] at t
  rw [Jets.excess_sup_self₁₀] at u
  unfold size gap; linarith

theorem abs_size_sub (h : w.Carry a) (k : w.Carry b) (os : On (w.U ∪ w.U' ∪ w.Q)ᶜ s) (or : On w.U'ᶜ r) : |w.size s r a - w.size s r b| ≤ w.gap a b := by
  have : w.gap b a = w.gap a b := by simp only [gap, dist_comm]
  rw [abs_le]; constructor <;> linarith [w.size_le h k os or, w.size_le k h os or]

theorem size_mark (z : On w.Q q.rel) (o : On w.U'ᶜ q.ker) (or : On w.U'ᶜ r) (i : Indep r w.N) (j : Indep q.ker w.N) :
    w.size s r (w.mark q) = exc (s ⊓ (q.src ⊓ w.N' ⊓ w.N)) (w.K' ⊔ (r ⊔ q.ker ⊔ w.K ⊔ q.rel)) := by
  have k : Indep (w.K' ⊔ q.rel ⊓ w.N') w.N :=
    On.indep_compl (Class.sup _ (On.inl w.on'.2) (Class.inf _ (On.inr z) (On.inl w.on'.1))) (On.compl w.on.1 w.disjoint.symm)
  have n {X : Ω.Sub Unit} (x : On w.U'ᶜ X) : Indep X w.N' := (On.indep_compl w.on'.1 x).symm
  have h := exc_sup_inf_eq_of_indep (X := s ⊓ (q.src ⊓ w.N' ⊓ w.N)) (A := w.K' ⊔ q.rel ⊓ w.N' ⊔ q.ker) (inf_le_of_right_le inf_le_right) w.le i (by sites)
  rw [k.sup_inf j] at h
  rw [← exc_sup_inf_eq_of_indep (inf_le_of_right_le (inf_le_of_left_le inf_le_right)) w.le'
    (n (Class.sup _ (Class.sup _ or o) (On.compl (On.inl w.on.2) w.disjoint'))) (n (On.compl (On.inr z) w.disjoint')), size]
  simp only [mark_src, mark_rel, mark_ker]
  convert h using 2 <;> ac_rfl

end Pads
end Rotations

namespace Surface.Var
open Rotations

variable [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {E : Profile G}

theorem abs_sizeOn_padded (e : S.IsCell E) (w : Pads Ω) (n : v.const w.N) (fK : v.field w.K) (h : w.Carry a) (fa : v.field a.ker) (fq : v.field q.ker)
    (fp : v.field p.ker) (oq : q.In (On w.Q)) (op : p.In (On R)) (c : (R ∪ (w.U ∪ w.U' ∪ w.Q)).Countable) (d : Disjoint (w.U ∪ w.U' ∪ w.Q) R) :
    |v.sizeOn E (p * ⟨a.src ⊓ w.N, a.rel ⊓ w.N, a.ker⟩) - v.sizeOn E (p * q) * exc w.N' w.K' * exc w.N w.K| ≤ w.gap a (w.mark q) := by
  obtain ⟨V, D, dV⟩ := v.exists_jetEmb e c
  have d₁ := w.disjoint
  have d₂ := w.disjoint'
  have os := On.compl op.src d
  simp only [Set.disjoint_union_left, Set.disjoint_union_right] at d dV d₁ d₂
  obtain ⟨vR, ⟨vU, vU'⟩, vQ⟩ := dV
  have off {p : JetPiece Ω} {R V : Set Site} (o : p.In (On R)) (d : Disjoint V R) : p.In (On Vᶜ) := ⟨On.compl o.src d, On.compl o.rel d, On.compl o.ker d⟩
  have mK : (v.field.toClass ⊓ On Vᶜ) w.K := ⟨fK, On.compl w.on.2 vU⟩
  have mN : (v.field.toClass ⊓ On Vᶜ) w.N := ⟨v.const_le n, On.compl w.on.1 vU⟩
  have ma : (v.field.toClass ⊓ On Vᶜ) a.ker := ⟨fa, On.compl h.on_ker (vU.union_right vQ)⟩
  have mq : (v.field.toClass ⊓ On Vᶜ) q.ker := ⟨fq, On.compl oq.ker vQ⟩
  have mp : (v.field.toClass ⊓ On Vᶜ) p.ker := ⟨fp, On.compl op.ker vR⟩
  have o' : (⟨w.N', w.K', ⊥⟩ : JetPiece Ω).In (On w.U') := ⟨w.on'.1, w.on'.2, Class.bot _⟩
  have eN := D.const n mN.2
  have f : v.field (p * q).ker := Class.sup _ fp fq
  have f' : v.field (p * q * ⟨w.N', w.K', ⊥⟩).ker := Class.sup _ f (Class.bot _)
  let w' : Pads Ω :=
    { w with
      U := V ∪ w.U
      K := D.emb w.K
      on := ⟨On.inr w.on.1, D.on fK mK.2 w.on.2⟩
      le := (D.emb.mono mK mN w.le).trans eN.le
      disjoint := (vU'.union_right vQ).union_left w.disjoint
      disjoint' := (vU'.symm.union_right d₂.1).union_right d₂.2 }
  have carry {a} (h : w.Carry a) (m : (v.field.toClass ⊓ On Vᶜ) a.ker) : w'.Carry ⟨a.src, a.rel, D.emb a.ker⟩ :=
    ⟨h.on_src, h.on_rel, On.mono (D.on m.1 m.2 h.on_ker) (Set.union_assoc ..).ge, h.src, h.rel, D.emb.mono mK m h.ker.1, (D.emb.mono m mN h.ker.2).trans eN.le⟩
  have mb : (v.field.toClass ⊓ On Vᶜ) (w.mark q).ker := Class.sup _ mK (Class.inf _ mq mN)
  have or : On w.U'ᶜ (p.rel ⊔ D.emb p.ker) := On.compl (Class.sup _ (On.inr op.rel) (D.on fp mp.2 op.ker)) (vU'.symm.union_right d.1.2)
  have key := w'.abs_size_sub (s := p.src) (carry h ma) (carry (w.carry_mark oq) mb)
    (On.compl op.src (((vR.union_left d.1.1).union_left d.1.2).union_left d.2)) or
  have i {X : Ω.Sub Unit} {R} (x : On (V ∪ R) X) (d : Disjoint w.U R) : Indep X w.N := (On.indep_compl w.on.1 (On.compl x (vU.symm.union_right d))).symm
  have mark : (⟨(w.mark q).src, (w.mark q).rel, D.emb (w.mark q).ker⟩ : JetPiece Ω) = w'.mark ⟨q.src, q.rel, D.emb q.ker⟩ := by
    refine JetPiece.ext rfl rfl ?_
    simp only [Pads.mark_ker, D.emb.map_sup mK (Class.inf _ mq mN), D.emb.map_inf mq mN, eN, w']
  refine le_of_eq_of_le ?_ (key.trans_eq ?_)
  · rw [mark, w'.size_mark (q := ⟨q.src, q.rel, D.emb q.ker⟩) oq.rel (On.compl (D.on fq mq.2 oq.ker) (vU'.symm.union_right d₂.2)) or
        (i (Class.sup _ (On.inr op.rel) (D.on fp mp.2 op.ker)) d.1.1) (i (D.on fq mq.2 oq.ker) d₁.2),
      ← v.sizeOn_mul_rel e f ((off op d.1.2).mul (off oq d₂.2)) (by simpa using w.on'.1) (by simpa using w.on'.2),
      ← v.sizeOn_mul_ker e f' n fK (((off op d.1.1).mul (off oq d₁.2)).mul (off o' d₁.1)) (by simpa using w.on.1) (by simpa using w.on.2),
      D.sizeOn_eq (p := p * q * JetPiece.mk w.N' w.K' ⊥ * JetPiece.mk w.N ⊥ w.K) (Class.sup _ f' fK)
        ((((off op vR).mul (off oq vQ)).mul (off o' vU')).mul ⟨mN.2, Class.bot _, mK.2⟩),
      D.sizeOn_eq (p := p * JetPiece.mk (a.src ⊓ w.N) (a.rel ⊓ w.N) a.ker) (Class.sup _ fp fa) ((off op vR).mul
        ⟨Class.inf _ (On.compl h.on_src (vU'.union_right vQ)) mN.2, Class.inf _ (On.compl h.on_rel (vU'.union_right vQ)) mN.2, ma.2⟩)]
    simp only [Pads.size, w', JetPiece.mul_src, JetPiece.mul_rel, JetPiece.mul_ker, sup_bot_eq, D.emb.map_sup mp ma, D.emb.map_sup (Class.sup _ mp mq) mK,
      D.emb.map_sup mp mq, inf_assoc]
    congr 3 <;> ac_rfl
  · simp only [Pads.gap, w', D.emb.dist_eq ma mb, ← D.emb.exc_apply_apply mN mK, eN]

theorem sizeOn_of_inf_le {B C K : Ω.Sub Unit} (e : S.IsCell E) (b : v.field B) (k : v.field K) (a : v.field A) (c : v.const C) (l : K ≤ A) (i : C ⊓ A ≤ K)
    (x : X ≤ C) (oZ : On R Z) (oB : On R B) (oC : On Rᶜ C) (oK : On Rᶜ K) (oA : On Rᶜ A) : v.sizeOn E ⟨X, Z, B ⊔ K⟩ = v.sizeOn E ⟨X, Z, B ⊔ A⟩ := by
  obtain ⟨V, D, ⟨ux : On _ X, uz : On _ Z, ub : On _ B⟩, uc : On _ C, uk : On _ K, ua : On _ A⟩ := v.exists_jetEmb_pieces e ⟨X, Z, B⟩ ⟨C, K, A⟩
  have s {X A : Ω.Sub Unit} (a : v.field A) (x : On Vᶜ X) (u : On Vᶜ A) : v.sizeOn E ⟨X, Z, B ⊔ A⟩ = exc X (Z ⊔ D.emb (B ⊔ A)) :=
    D.sizeOn_eq (p := ⟨X, Z, B ⊔ A⟩) (Class.sup _ b a) ⟨x, uz, Class.sup _ ub u⟩
  have h {A : Ω.Sub Unit} (a : v.field A) (o : On Rᶜ A) (u : On Vᶜ A) : exc C (Z ⊔ D.emb (B ⊔ A)) = v.sizeOn E ⟨⊤, Z, B⟩ * exc C A := by
    rw [← s a uc u, ← v.sizeOn_mul_ker (p := ⟨⊤, Z, B⟩) e b c a ⟨Class.top _, oZ, oB⟩ oC o]
    congr 1; apply JetPiece.ext <;> simp
  have r := h k oK uk
  rw [excess_eq_rank_sub_rank_inf₂ C K, le_antisymm (inf_le_inf_left C l) (le_inf inf_le_left i), ← excess_eq_rank_sub_rank_inf₂, ← h a oA ua, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at r
  rw [s k ux uk, s a ux ua, ← Jets.excess_inf_of_le₈ x, inf_comm, eq_of_le_of_rk_le (inf_le_inf_left C (sup_le_sup_left (D.emb.mono (X := B ⊔ K) (Y := B ⊔ A)
    (Class.sup _ ⟨b, ub⟩ ⟨k, uk⟩) (Class.sup _ ⟨b, ub⟩ ⟨a, ua⟩) (sup_le_sup_left l B)) Z)) (by linarith), inf_comm, Jets.excess_inf_of_le₈ x]

end Surface.Var
end SteinbergRankThree
