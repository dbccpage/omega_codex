import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GenericPoints
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.StarJets
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P'] {T T' : Frame Ω G P} {ψ : Profile G}

@[simps] def Frame.restrict (T : Frame Ω G P) (Q : SubMulAction G P) : Frame Ω G Q :=
  { T with
    K x := T.K x, on_K x := T.on_K x, K_zero x := T.K_zero x, K_sup x := T.K_sup x, K_smul g x := T.K_smul g x, exc_le x _ _ := T.exc_le x }

theorem Frame.exists_descent (T : Frame Ω G P) {N : SubField Ω} (s : N T.space) (k : ∀ x ψ, N (T.K x ψ)) : ∃ U : Frame N.lin G P, U.map N.incl = T := by
  obtain ⟨X, a⟩ := N.exists_incl s
  choose K b using fun x ψ => N.exists_incl (k x ψ)
  exact ⟨⟨X, K, _, _, _, T.width_pos, T.unit_pos, T.countable, N.incl.on_iff.1 (a ▸ T.on_space), fun x ψ => N.incl.on_iff.1 (b x ψ ▸ T.on_K x ψ),
    by rw [← N.incl.rk_eq, a, T.rk_space], fun x => N.incl.eq_iff.1 (by rw [a, b, T.K_zero]),
    fun x _ _ => N.incl.eq_iff.1 (by rw [N.incl.map_inf, b, b, b, T.K_sup]), fun _ _ _ => N.incl.eq_iff.1 (by rw [b, b, T.K_smul]),
    fun x _ _ l => by rw [← N.incl.excess_hom_eq, b, b]; exact T.exc_le x l⟩, Frame.ext a (funext₂ b) rfl rfl rfl⟩

namespace Surface
variable [Complete Ω] [Complete Ω'] {S : Surface Ω G P} {S' : Surface Ω' G P'} {F : S.Ground}

namespace Ground.Independent
variable {z : ℕ → P} (h : F.Independent z) (m : T ∈ F.frames)
include h m

theorem excess_inf_sup_kernel_le {X Y} (a : F.const X) (c : F.const Y) {n} {β : Fin n → Profile G} (f : ∀ j, S.Fits T (β j))
    (r : ∀ j x, F.Generic x → ∀ y, rk (Y ⊔ T.K x (β j)) ≤ rk (Y ⊔ T.K y (β j))) {y : Fin n → P} (q : ∀ j, F.Rational (y j)) :
    exc X (univ.inf fun j => Y ⊔ T.K (y j) (β j)) ≤ exc X (univ.inf fun j : Fin n => Y ⊔ T.K (z j) (β j)) := by
  simp only [excess_eq_rank_sub_rank_inf₂, sub_le_sub_iff_left]
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    simp only [Fin.univ_castSuccEmb, inf_cons, inf_map, ← inf_assoc]
    refine le_trans ?_ (ih (F.const.inf a (F.const.sup c (q _ T m _))) (fun j => f j.castSucc) (fun _ => r _) fun j => q j.castSucc)
    obtain ⟨F', l, g, o⟩ := h n
    have u : F'.const (X ⊓ univ.inf fun j : Fin n => Y ⊔ T.K (z j) (β j.castSucc)) :=
      F'.const.inf (l.const a) (F'.const.finsetInf fun j _ => F'.const.sup (l.const c) (o j j.2 T (l.frames m) _))
    have s := Var.specialises ⟨F', _, g⟩ (fun _ : Unit => l.frames m) (fun _ => f (.last n)) (y (.last n))
    have key {X} (u : F'.const X) : rk (X ⊓ (Y ⊔ T.K (z n) (β (.last n)))) ≤ rk (X ⊓ (Y ⊔ T.K (y (.last n)) (β (.last n)))) := by
      have e (K) : rk (X ⊓ (Y ⊔ K)) = rk X + rk (Y ⊔ K) - rk K - rk (X ⊔ Y) + rk (K ⊓ (X ⊔ Y)) := by
        have := rk_sup_add_inf K (X ⊔ Y); rw [sup_comm, sup_assoc] at this; linarith [rk_sup_add_inf X (Y ⊔ K)]
      rw [e, e, s.rk_eq ()]
      exact add_le_add (by linarith [r (.last n) _ (g.anti l) (y (.last n))]) (s.le_rk_inf () (F'.const.sup u (l.const c)))
    rw [inf_right_comm, inf_right_comm X (_ ⊔ _)]; exact key u

theorem D_restrict [IsRich Ω] (m' : T' ∈ F.frames) {Q : SubMulAction G P} (q : ∀ n, z n ∈ Q) (f : S.Fits T ψ) (f' : S.Fits T' ψ)
    (d : Disjoint T.sites T'.sites) : (T.restrict Q).D (T'.restrict Q) ψ = T.D T' ψ := by
  refine le_antisymm (le_D_of_tendsto f f' d fun A B i => ?_) (Frame.le_D.2 ⟨T.D_le T' ψ, fun x _ _ => T.D_le_box T' x⟩)
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (exc_nonneg ..), fun ε p => ?_⟩
  let X (n) := (range n).inf fun j => T.box T' (z j) A B
  obtain ⟨n, a⟩ : ∃ n, exc (X n) (T.box T' (z n) A B) < ε := by
    obtain ⟨n, a⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ n, rk (X n)) p)
    have := ciInf_le (f := fun n => rk (X n)) ⟨0, Set.forall_mem_range.2 fun _ => rk_nonneg _⟩ (n + 1)
    rw [show X (n + 1) = X n ⊓ T.box T' (z n) A B by simp [X, range_add_one, inf_comm]] at this
    exact ⟨n, by rw [excess_eq_rank_sub_rank_inf₂]; linarith⟩
  obtain ⟨F', l, g, o⟩ := h n
  let v : S.Var := ⟨F', _, g⟩
  have k := l.frames m; have k' := l.frames m'
  have c : F'.const (X n) := F'.const.finsetInf fun j u => have o := o j (mem_range.1 u)
    F'.const.sup (F'.const.inf (o T k A) (F'.const_space k')) (F'.const.inf (F'.const_space k) (o T' k' B))
  have b : v.Values (T.box T' v.pt A B) (T.box T' · A B) :=
    ((v.values_K k A).inf (v.values_const (v.const_space k'))).sup ((v.values_const (v.const_space k)).inf (v.values_K k' B))
  exact ((v.tendsto_excess₂ (v.values_const c) b).eventually_lt_const a).mono fun _ =>
    (excess_mono₃ (Finset.le_inf fun j _ => (T.restrict Q).D_le_box (T'.restrict Q) ⟨_, q j⟩ i) le_rfl).trans_lt

end Ground.Independent

theorem Ext.K_eq_bot (e : S.Ext S') (m : T ∈ F.frames) (h : ∀ x, T.K x ψ = ⊥) {z} (g : (e.ground F).Generic z) : (e.frame T).K z ψ = ⊥ :=
  rk_eq_zero.1 <| tendsto_nhds_unique ((Var.tendsto_rk _ (Var.values_K ⟨_, _, g⟩ ⟨T, m, rfl⟩ ψ)).comp e.tendsto_generic) <| by
    simp [Function.comp_def, e.K_eq (F.subset m), h]

theorem Ext.exists_restrict [IsRich Ω] [IsRich Ω'] (e : S.Ext S') (c : IsConnected F.frames) {z} (h : (e.ground S.ground).Independent z)
    {Q : SubMulAction G P'} (q : ∀ n, z n ∈ Q) (g : ∀ x ∈ Q, (e.ground F).Generic x) :
    ∃ S₀ : Surface Ω' G Q, S₀.bound = S.bound ∧ S₀.nhd = S.nhd ∧ S₀.frames = (fun T => (e.frame T).restrict Q) '' F.frames := by
  let R : Frames Ω' G Q := ⟨(fun T => (e.frame T).restrict Q) '' F.frames, S.bound, S.nhd⟩
  have fits {U ψ} (f : R.Fits U ψ) : ∃ T, (e.frame T).restrict Q = U ∧ S.Fits T ψ := by
    obtain ⟨T, m, rfl⟩ := f.mem; exact ⟨T, rfl, F.subset m, f.small, f.wide.trans_eq (e.width_eq (F.subset m))⟩
  have star {ι} [Fintype ι] {U M} {α : ι → Profile G} (s : R.IsStar U M α) : ∃ T L, (e.frame T).restrict Q = U ∧
      (fun i => (e.frame (L i)).restrict Q) = M ∧ S.IsStar T L α ∧ S'.IsStar (e.frame T) (fun i => e.frame (L i)) α ∧ ∀ i, S.Fits T (α i) := by
    obtain ⟨T, m, rfl⟩ := s.mem
    replace m := F.subset m
    choose L r f using fun i => fits (s.fits i)
    obtain rfl := funext r
    have w := s.wide.trans_eq (e.width_eq m)
    exact ⟨T, L, rfl, rfl, ⟨m, w, f, fun i => (e.disjoint m (f i).mem).1 (s.root i), fun i j n => (e.disjoint (f i).mem (f j).mem).1 (s.leaves n)⟩,
      ⟨e.mem m, e.bound_eq ▸ s.wide, fun i => e.fits (f i), s.root, s.leaves⟩, fun i => ⟨m, (f i).small,
        (mul_le_mul_of_nonneg_left (single_le_sum (fun k _ => (α k).peak_nonneg) (mem_univ i)) S.bound_pos.le).trans w⟩⟩
  have D {T T' ψ} (f : S.Fits T ψ) (f' : S.Fits T' ψ) := h.D_restrict ⟨T, f.mem, rfl⟩ ⟨T', f'.mem, rfl⟩ q (e.fits f) (e.fits f')
  have rat (x) : (e.ground S.ground).Rational (e.pt x) := e.rational_iff.2 fun _ _ _ => trivial
  refine ⟨{ R with
    one_le_bound := S.one_le_bound, nhd_mem := S.nhd_mem, compact_nhd := S.compact_nhd
    exists_frame p := have ⟨T, m, w⟩ := F.exists_frame p; ⟨_, ⟨T, m, rfl⟩, (e.width_eq (F.subset m)).trans w⟩
    translate_mem := by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, F.translate_mem m g, congrArg (·.restrict Q) (e.frame_translate (F.subset m) g)⟩
    move_mem := by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, F.move_mem m g, congrArg (·.restrict Q) (e.frame_move (F.subset m) g)⟩
    exc_K f x := by obtain ⟨T, rfl, u⟩ := fits f; exact S'.exc_K (e.fits u) x
    le_layer f f' d x _ _ _ _ := by
      obtain ⟨T, rfl, u⟩ := fits f; obtain ⟨T', rfl, v⟩ := fits f'
      rw [D u v d]; exact S'.le_layer (e.fits u) (e.fits v) d x
    mul_le_of_cover s f f' d c w x _ _ := by
      obtain ⟨T, rfl, u⟩ := fits f; obtain ⟨T', rfl, v⟩ := fits f'
      rw [D u v d]; exact S'.mul_le_of_cover s (e.fits u) (e.fits v) d (e.nhd_eq ▸ c) (e.bound_eq ▸ w) x
    connected n := (c n).imp fun _ H w p => have ⟨T, m, a, b⟩ := H w p
      ⟨_, ⟨T, m, rfl⟩, (e.width_eq (F.subset m)).trans a, fun x => e.K_eq_bot m b (g x x.2)⟩
    star_le s := by
      obtain ⟨T, L, rfl, rfl, a, b, f⟩ := star s
      simp only [D (f _) (a.fits _) (b.root _)]; exact (S'.star_le b).trans_eq (by rw [e.bound_eq]; rfl)
    grids {ψ} s := ?_
    lists w₀ w α ε p := ?_ }, rfl, rfl, rfl⟩
  · obtain ⟨δ, p, w, H⟩ := S.grids s
    refine ⟨δ, p, max w (S.bound * ψ.peak), ?_⟩
    rintro t a _ ⟨T, m, rfl⟩ l
    replace m := F.subset m
    simp only [Frame.restrict_width, e.width_eq m, mul_max_of_nonneg _ _ a.le, max_le_iff] at l ⊢
    obtain ⟨n, x, u, v⟩ := H t a T m l.1
    have f := e.fits (ψ := t • ψ) ⟨m, (ψ.tsupport_smul_subset t).trans s, by simpa [a.le, mul_left_comm t] using l.2⟩
    have := h.excess_inf_sup_kernel_le ⟨T, m, rfl⟩ (e.emb.range_self T.space) (Class.bot _) (fun _ => f) (by simp [S'.rk_K f]) fun j => rat (x j)
    simp only [bot_sup_eq, e.K_eq m, ← Hom.map_finsetInf, Emb.excess_hom_eq] at this
    exact ⟨n, fun j => ⟨_, q j⟩, u, by simpa [e.unit_eq m, e.space_eq m] using v.trans this⟩
  obtain n | o := le_or_gt w₀ 0
  · exact ⟨0, 0, by simp, by simp; positivity, fun t a T _ _ r => by nlinarith [T.width_pos]⟩
  obtain ⟨n, β, u, v, H⟩ := S.lists w₀ w α _ (lt_min p (div_pos o S.bound_pos))
  refine ⟨n, β, fun j => ⟨(u j).1, fun g => ((u j).2 g).trans (min_le_left ..)⟩, v.trans (by simp [R]), fun t t₀ U M s r r' => ⟨fun j => ⟨_, q j⟩, ?_⟩⟩
  obtain ⟨T, L, rfl, rfl, a, b, f⟩ := star s
  have m := a.mem; have l (i) := (a.fits i).mem
  simp only [Frame.restrict_width, e.width_eq m, e.width_eq (l _)] at r r'
  obtain ⟨x, H⟩ := H t t₀ T L a r r'
  have k (j) := e.fits (ψ := t • β j) ⟨m, ((β j).tsupport_smul_subset t).trans (u j).1, by
    simpa [r, t₀.le, t₀, mul_left_comm S.bound, ← le_div_iff₀' S.bound_pos] using (Divisor.peak_le.2 (u j).2).trans (min_le_right ..)⟩
  have := h.excess_inf_sup_kernel_le ⟨T, m, rfl⟩ (e.emb.range_self (T.space ⊓ univ.inf fun i => (L i).space))
    (Class.finsetSup _ fun i _ => ⟨_, trivial, (e.D_eq m (l i) (a.root i) _).symm⟩) k
    (fun j x g => Var.rk_star_sup_K_le b (k j) ⟨_, x, g⟩ ⟨T, m, rfl⟩ fun i => ⟨_, l i, rfl⟩) fun j => rat (x j)
  conv_lhs at this => simp only [e.K_eq m, e.D_eq m (l _) (a.root _), ← Hom.map_finsetSup, ← Hom.map_sup, ← Hom.map_finsetInf, Emb.excess_hom_eq]
  simp only [Hom.map_inf, Hom.map_finsetInf, ← e.space_eq m, ← e.space_eq (l _)] at this
  simp only [D (f _) (a.fits _) (b.root _), Frame.restrict_unit, e.unit_eq m, e.unit_eq (l _)]
  refine le_trans ?_ (H.trans this)
  have := T.unit_pos
  gcongr ?_ * _
  · exact prod_nonneg fun i _ => mul_nonneg (L i).unit_pos.le (Divisor.area_nonneg _)
  · gcongr; exact min_le_left ..

end Surface
end SteinbergRankThree
