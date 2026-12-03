import DeadTable
import DeadBatchSound
namespace N8Audit.DeadArchive
theorem all_vectors : every (vectorOK coords signs) 688307 = true :=
  batch_sound coords signs 688307 (by native_decide)
end N8Audit.DeadArchive
